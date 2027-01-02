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
