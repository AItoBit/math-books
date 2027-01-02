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
