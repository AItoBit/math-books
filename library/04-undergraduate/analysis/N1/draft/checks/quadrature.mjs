// Exact-arithmetic checks for the examples and selected dyadic enclosures.
function gcd(a, b) {
  while (b !== 0n) {
    const remainder = a % b;
    a = b;
    b = remainder;
  }
  return a < 0n ? -a : a;
}

function q(a, b = 1n) {
  const divisor = gcd(a, b);
  const sign = b < 0n ? -1n : 1n;
  return [sign * a / divisor, sign * b / divisor];
}

const add = ([a, b], [c, d]) => q(a * d + c * b, b * d);
const neg = ([a, b]) => q(-a, b);
const sub = (a, b) => add(a, neg(b));
const mul = ([a, b], [c, d]) => q(a * c, b * d);
const abs = ([a, b]) => q(a < 0n ? -a : a, b);
const le = ([a, b], [c, d]) => a * d <= c * b;
const eq = (a, b) => le(a, b) && le(b, a);

function check(condition, message) {
  if (!condition) throw new Error(message);
}

// Compute with a flat grid, independently of the Lean definition's recursion.
function sums(a, b, f, depth) {
  const panels = 2 ** depth;
  const step = mul(sub(b, a), q(1n, BigInt(panels)));
  let lower = q(0n);
  let upper = q(0n);
  for (let j = 0; j < panels; j++) {
    lower = add(lower, mul(step, f(add(a, mul(step, q(BigInt(j)))))));
    upper = add(upper, mul(step, f(add(a, mul(step, q(BigInt(j + 1)))))));
  }
  return [lower, upper];
}

let cases = 0;
for (let start = 0n; start < 7n; start++) {
  for (let width = 0n; width < 7n; width++) {
    for (let scale = 0n; scale < 4n; scale++) {
      const a = q(start, 5n);
      const b = add(a, q(width, 3n));
      const offset = q(start - 4n, 7n);
      const f = x => add(mul(q(scale), mul(x, x)), offset);
      const primitive = x => add(mul(q(scale, 3n), mul(x, mul(x, x))), mul(offset, x));
      const integral = sub(primitive(b), primitive(a));
      for (let depth = 0; depth <= 5; depth++) {
        const [lower, upper] = sums(a, b, f, depth);
        check(le(lower, integral) && le(integral, upper), "enclosure");
        const budget = mul(q(1n, 2n ** BigInt(depth)), mul(sub(b, a), sub(f(b), f(a))));
        check(eq(sub(upper, lower), budget), "endpoint cancellation");
        const midpoint = mul(q(1n, 2n), add(lower, upper));
        const halfBudget = mul(q(1n, 2n), budget);
        check(le(abs(sub(midpoint, integral)), halfBudget), "trapezoid budget");
        for (const shift of [q(-1n, 19n), q(0n), q(1n, 19n)]) {
          check(le(abs(sub(add(midpoint, shift), integral)), add(abs(shift), halfBudget)),
            "reported-value budget");
        }
        cases++;
      }
    }
  }
}

const [left, right] = sums(q(0n), q(1n), x => sub(mul(x, x), q(1n)), 1);
check(eq(left, q(-7n, 8n)) && eq(right, q(-3n, 8n)), "shifted square example");
const [falseLeft, falseRight] = sums(q(0n), q(1n), x => sub(mul(x, x), x), 0);
const counterIntegral = sub(q(1n, 3n), q(1n, 2n));
check(eq(falseLeft, q(0n)) && eq(falseRight, q(0n)) &&
  eq(counterIntegral, q(-1n, 6n)) && !le(falseLeft, counterIntegral), "counterexample");

console.log("Passed " + cases + " dyadic cases and both worked endpoint examples.");

// Independent signed-error checks using exact rational polynomials.
const evaluate = (coefficients, x) =>
  coefficients.reduceRight((value, coefficient) => add(coefficient, mul(x, value)), q(0n));

function polynomialIntegral(coefficients, a, b) {
  const primitive = [q(0n), ...coefficients.map((coefficient, degree) =>
    mul(coefficient, q(1n, BigInt(degree + 1))))];
  return sub(evaluate(primitive, b), evaluate(primitive, a));
}

function polynomialProduct(left, right) {
  const coefficients = Array.from({ length: left.length + right.length - 1 }, () => q(0n));
  for (const [i, a] of left.entries()) {
    for (const [j, b] of right.entries()) {
      coefficients[i + j] = add(coefficients[i + j], mul(a, b));
    }
  }
  return coefficients;
}

const casesForSignedError = [
  { rate: [1n, -2n], lower: 0n, upper: 0n },
  { rate: [0n, 0n, 1n], lower: 2n, upper: 2n },
  { rate: [3n, -1n, -2n], lower: -4n, upper: -4n },
  { rate: [1n, 0n, 0n, 1n], lower: -12n, upper: 12n },
  { rate: [0n, -1n, 1n, 0n, 1n], lower: 2n, upper: 50n },
  { rate: [0n, -1n, -1n, 0n, -1n], lower: -50n, upper: -2n },
];

let panelIdentities = 0;
let signedEnclosures = 0;
for (let start = -6n; start <= 6n; start++) {
  for (let end = start; end <= 6n; end++) {
    const a = q(start, 3n);
    const b = q(end, 3n);
    const width = sub(b, a);
    const weight = [neg(mul(a, b)), add(a, b), q(-1n)];
    for (const { rate, lower, upper } of casesForSignedError) {
      const polynomial = rate.map(coefficient => q(coefficient));
      const curvature = rate.slice(2).map((coefficient, index) =>
        q(coefficient * BigInt((index + 2) * (index + 1))));
      const exact = polynomialIntegral(polynomial, a, b);
      const weightedCurvature = polynomialIntegral(polynomialProduct(weight, curvature), a, b);
      for (let depth = 0; depth <= 4; depth++) {
        const [leftSum, rightSum] = sums(a, b, x => evaluate(polynomial, x), depth);
        const estimate = mul(q(1n, 2n), add(leftSum, rightSum));
        const error = sub(estimate, exact);
        if (depth === 0) {
          check(eq(mul(q(2n), error), weightedCurvature), "weighted-curvature identity");
          panelIdentities++;
        }
        const scale = mul(mul(width, mul(width, width)), q(1n, 12n * 4n ** BigInt(depth)));
        check(le(mul(q(lower), scale), error) && le(error, mul(q(upper), scale)),
          "signed curvature enclosure");
        signedEnclosures++;
      }
    }
  }
}

for (const [depth, expectedError] of [[0, q(4n, 3n)], [1, q(1n, 3n)]]) {
  const [leftSum, rightSum] = sums(q(-1n), q(1n), x => mul(x, x), depth);
  const error = sub(mul(q(1n, 2n), add(leftSum, rightSum)), q(2n, 3n));
  check(eq(error, expectedError), "symmetric square example");
}

console.log("Passed " + panelIdentities + " weighted panel identities, " +
  signedEnclosures + " signed enclosures and both symmetric-square computations.");

// Attach independently computed certificates for adjacent cubic blocks.
const cubics = [
  [1n, -2n, 0n, 0n],
  [0n, -1n, 1n, 0n],
  [0n, 0n, 0n, 1n],
  [1n, 0n, -2n, -1n],
  [-2n, 1n, 3n, 2n],
];
const min = (a, b) => le(a, b) ? a : b;
const max = (a, b) => le(a, b) ? b : a;
const average = (a, b) => mul(q(1n, 2n), add(a, b));

function curvatureBlock(coefficients, curvature, a, b, depth) {
  const width = sub(b, a);
  const scale = mul(mul(width, mul(width, width)), q(1n, 12n * 4n ** BigInt(depth)));
  const [leftSum, rightSum] = sums(a, b, x => evaluate(coefficients, x), depth);
  const start = evaluate(curvature, a);
  const end = evaluate(curvature, b);
  return { scale, estimate: average(leftSum, rightSum), low: min(start, end), high: max(start, end) };
}

function checkSplit(raw, a, b, c, leftDepth, rightDepth) {
  const polynomial = raw.map(coefficient => q(coefficient));
  const curvature = [q(2n * raw[2]), q(6n * raw[3])];
  const left = curvatureBlock(polynomial, curvature, a, b, leftDepth);
  const right = curvatureBlock(polynomial, curvature, b, c, rightDepth);
  const estimate = add(left.estimate, right.estimate);
  const lower = add(mul(left.low, left.scale), mul(right.low, right.scale));
  const upper = add(mul(left.high, left.scale), mul(right.high, right.scale));
  const integral = polynomialIntegral(polynomial, a, c);
  const corrected = sub(estimate, average(lower, upper));
  const radius = average(sub(upper, lower), q(0n));
  const combinedScale = add(left.scale, right.scale);
  const globalLower = mul(min(left.low, right.low), combinedScale);
  const globalUpper = mul(max(left.high, right.high), combinedScale);
  check(le(lower, sub(estimate, integral)) && le(sub(estimate, integral), upper),
    "local certificate composition");
  check(le(abs(sub(corrected, integral)), radius), "centered certificate");
  check(le(globalLower, lower) && le(upper, globalUpper), "global range contains local range");
  return { estimate, lower, upper, integral, corrected, radius, globalLower, globalUpper };
}

let splitCases = 0;
for (let i = -4n; i <= 4n; i++) {
  for (let j = i; j <= 4n; j++) {
    for (let k = j; k <= 4n; k++) {
      for (const cubic of cubics) {
        for (let leftDepth = 0; leftDepth <= 2; leftDepth++) {
          for (let rightDepth = 0; rightDepth <= 2; rightDepth++) {
            checkSplit(cubic, q(i, 2n), q(j, 2n), q(k, 2n), leftDepth, rightDepth);
            splitCases++;
          }
        }
      }
    }
  }
}

const splitCubic = [0n, 0n, 0n, 1n];
const splitExample = checkSplit(splitCubic, q(-2n), q(0n), q(1n), 1, 0);
check(eq(splitExample.estimate, q(-9n, 2n)) && eq(splitExample.integral, q(-15n, 4n)) &&
  eq(splitExample.lower, q(-2n)) && eq(splitExample.upper, q(1n, 2n)) &&
  eq(splitExample.corrected, q(-15n, 4n)) && eq(splitExample.radius, q(5n, 4n)) &&
  eq(splitExample.globalLower, q(-3n)) && eq(splitExample.globalUpper, q(3n, 2n)),
"worked cubic split example");
const asymmetricOdd = checkSplit(splitCubic, q(-1n), q(0n), q(1n), 0, 1);
check(eq(asymmetricOdd.estimate, q(-3n, 16n)) && eq(asymmetricOdd.integral, q(0n)),
"odd cubic asymmetric mesh");
const refineLeft = checkSplit(splitCubic, q(-2n), q(0n), q(1n), 2, 0);
const refineRight = checkSplit(splitCubic, q(-2n), q(0n), q(1n), 1, 1);
check(eq(refineLeft.radius, q(1n, 2n)) && eq(refineRight.radius, q(17n, 16n)),
"refinement comparison");
console.log("Passed " + splitCases + " composite certificates and three worked comparisons.");

// Compare a local quartering step and its panel cost against the combined certificate.
let refinementCases = 0;
for (let l = 0n; l <= 8n; l++) {
  for (let r = 0n; r <= 8n; r++) {
    for (let leftDepth = 0n; leftDepth <= 3n; leftDepth++) {
      for (let rightDepth = 0n; rightDepth <= 3n; rightDepth++) {
        const left = q(l, 4n ** leftDepth);
        const right = q(r, 4n ** rightDepth);
        const leftCost = q(2n ** leftDepth);
        const rightCost = q(2n ** rightDepth);
        const leftAfter = mul(q(1n, 4n), left);
        const rightAfter = mul(q(1n, 4n), right);
        const current = add(left, right);
        const leftOnly = add(leftAfter, right);
        const rightOnly = add(left, rightAfter);
        const leftGain = sub(current, leftOnly);
        const rightGain = sub(current, rightOnly);
        const leftRate = mul(leftGain, q(1n, 2n ** leftDepth));
        const rightRate = mul(rightGain, q(1n, 2n ** rightDepth));
        check(eq(leftGain, mul(q(3n, 4n), left)), "refinement gain on the left");
        check(eq(rightGain, mul(q(3n, 4n), right)), "refinement gain on the right");
        check(le(leftRate, rightRate) === le(mul(left, rightCost), mul(right, leftCost)),
          "ordering the gains per new panel");
        for (const tolerance of [q(0n), q(1n, 2n), q(1n), leftOnly, rightOnly]) {
          const shortfall = sub(current, tolerance);
          check(le(leftOnly, tolerance) === le(shortfall, leftGain), "left tolerance test");
          check(le(rightOnly, tolerance) === le(shortfall, rightGain), "right tolerance test");
        }
        refinementCases++;
      }
    }
  }
}

const greedyFirst = add(q(1n), q(3n, 20n));
const alternativeFirst = add(q(1n, 4n), q(3n, 5n));
check(le(q(3n, 8n), q(9n, 20n)) && !eq(q(3n, 8n), q(9n, 20n)), "strict rate comparison");
check(eq(greedyFirst, q(23n, 20n)) && !le(greedyFirst, q(1n)) &&
  eq(alternativeFirst, q(17n, 20n)) && le(alternativeFirst, q(1n)), "budget counterexample");
console.log("Passed " + refinementCases + " exact refinement comparisons and the budget counterexample.");

// Compare the finite grid against a search that follows affordable single refinements.
function netCost(start, extra) {
  return 2n ** (start + extra) - 2n ** start;
}

function radiusAt(left, right, i, j) {
  return add(mul(left, q(1n, 4n ** i)), mul(right, q(1n, 4n ** j)));
}

function bestInGrid(left, right, leftStart, rightStart, budget) {
  let best = { i: 0n, j: 0n, radius: add(left, right) };
  for (let i = 0n; i <= budget; i++) {
    for (let j = 0n; j <= budget; j++) {
      if (netCost(leftStart, i) + netCost(rightStart, j) > budget) continue;
      const radius = radiusAt(left, right, i, j);
      if (!le(best.radius, radius)) best = { i, j, radius };
    }
  }
  return best;
}

function attainableRadii(left, right, leftPanels, rightPanels, budget) {
  const radii = [add(left, right)];
  if (leftPanels <= budget) {
    radii.push(...attainableRadii(mul(left, q(1n, 4n)), right, 2n * leftPanels,
      rightPanels, budget - leftPanels));
  }
  if (rightPanels <= budget) {
    radii.push(...attainableRadii(left, mul(right, q(1n, 4n)), leftPanels,
      2n * rightPanels, budget - rightPanels));
  }
  return radii;
}

let allocationCases = 0;
for (let s = 0n; s <= 2n; s++) {
  for (let t = 0n; t <= 2n; t++) {
    for (const left of [q(0n), q(1n, 6n), q(2n, 3n), q(1n)]) {
      for (const right of [q(0n), q(1n, 4n), q(3n, 5n), q(3n, 2n)]) {
        let previous = add(left, right);
        for (let budget = 0n; budget <= 12n; budget++) {
          const best = bestInGrid(left, right, s, t, budget);
          const radii = attainableRadii(left, right, 2n ** s, 2n ** t, budget);
          check(netCost(s, best.i) + netCost(t, best.j) <= budget, "returned mesh is affordable");
          check(eq(best.radius, radii.reduce(min)), "grid minimum equals refinement search");
          check(le(best.radius, previous), "more budget preserves the previous certificate");
          previous = best.radius;
          allocationCases++;
        }
      }
    }
  }
}

const twoPanelBest = bestInGrid(q(1n), q(3n, 5n), 1n, 0n, 2n);
check(twoPanelBest.i === 1n && twoPanelBest.j === 0n && eq(twoPanelBest.radius, q(17n, 20n)),
  "exact two-panel optimum");
check(netCost(0n, 2n) === netCost(1n, 1n) + netCost(0n, 1n) &&
  eq(radiusAt(q(1n), q(3n, 5n), 0n, 2n), q(83n, 80n)) &&
  eq(radiusAt(q(1n), q(3n, 5n), 1n, 1n), q(2n, 5n)), "equal-cost comparison");
console.log("Passed " + allocationCases + " exact allocation comparisons and both budget examples.");

// Compare tabulation with individual refinements in any order.
function tabulatedPlan(blocks, budget) {
  let suffix = Array.from({ length: budget + 1 }, () => ({ depths: [], radius: q(0n) }));
  for (const [start, radius] of blocks.slice().reverse()) {
    suffix = suffix.map((_, remaining) => {
      let best = null;
      for (let k = 0n; netCost(start, k) <= BigInt(remaining); k++) {
        const tail = suffix[remaining - Number(netCost(start, k))];
        const value = add(mul(radius, q(1n, 4n ** k)), tail.radius);
        if (best === null || !le(best.radius, value)) {
          best = { depths: [k, ...tail.depths], radius: value };
        }
      }
      return best;
    });
  }
  return suffix[budget];
}

function optimumBySteps(blocks, budget) {
  let value = blocks.map(([, radius]) => radius).reduce(add, q(0n));
  for (const [index, [depth, radius]] of blocks.entries()) {
    const cost = Number(2n ** depth);
    if (cost > budget) continue;
    const updated = blocks.map((block, i) => i === index ? [depth + 1n, mul(radius, q(1n, 4n))] : block);
    value = min(value, optimumBySteps(updated, budget - cost));
  }
  return value;
}

let recurrenceCases = 0;
for (const blocks of [
  [],
  [[0n, q(0n)]],
  [[0n, q(1n)], [1n, q(2n)], [1n, q(3n)]],
  [[0n, q(0n)], [0n, q(1n, 3n)], [0n, q(1n, 3n)]],
  [[2n, q(5n, 8n)], [0n, q(3n, 7n)], [3n, q(4n)], [1n, q(9n, 4n)]],
]) {
  for (let budget = 0; budget <= 12; budget++) {
    const { depths, radius } = tabulatedPlan(blocks, budget);
    const total = blocks.reduce((cost, [start], i) => cost + netCost(start, depths[i]), 0n);
    const rebuilt = blocks.reduce((value, [, r], i) => add(value, mul(r, q(1n, 4n ** depths[i]))), q(0n));
    check(depths.length === blocks.length && total <= BigInt(budget), "feasible tabulated plan");
    check(eq(radius, rebuilt) && eq(radius, optimumBySteps(blocks, budget)), "tabulated optimum");
    recurrenceCases++;
  }
}
const threeBlock = tabulatedPlan([[0n, q(1n)], [1n, q(2n)], [1n, q(3n)]], 1);
check(threeBlock.depths.join() === "1,0,0" && eq(threeBlock.radius, q(21n, 4n)),
  "three-block worked example");
console.log("Passed " + recurrenceCases + " exact suffix-table comparisons and the three-block example.");
