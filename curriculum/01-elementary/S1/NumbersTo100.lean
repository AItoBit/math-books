import Lean

/-!
# Numbers to 100

## Counting tells how many

Put four counters on a table. Touch each counter once and say “one,
two, three, four.” The last word tells how many counters are on the
table. If the counters are pushed farther apart, the count stays four.
Each counter in the old arrangement has one partner in the new one.

Zero is the number of counters in an empty tray. The **next number**
after a number is the count you get by adding one counter. Starting
at zero and taking one step at a time gives the natural numbers. In
Lean, the type of natural numbers is called `Nat`.

**Worked example.** A tray has six counters. Add one. There are seven.
Move that new counter to the other end of the tray. The count is still
seven. The move changes which counter you touch first.

**Practice.** A tray starts empty. Put in one blue counter, then one
red counter, then one green counter. What counts do you say after the
three moves? What would change if you put the green counter in first?

**Solution.** The counts are one, two, and three. The color you touch at
each step can change. The counts after each move stay the same.
-/

namespace MathBooks.NumbersTo100

example : Nat.succ (Nat.succ (Nat.succ 0)) = 3 := rfl

/-!
## Making a bundle of ten

Lay out twenty-seven sticks. Put ten sticks in one bundle and ten in
another. Seven sticks are left loose. We write **27** because there are
two tens and seven ones.

The symbol 2 is a **digit** in the tens place. Its value there is twenty.
The 7 is a digit in the ones place. Its value is seven. A digit is one of
the symbols 0 through 9. The **place** of a digit tells us how much each
of its groups is worth.

You can test this idea by swapping the digits. In 72, there are seven
bundles and two loose sticks. In 27, there are two bundles and seven loose
sticks. The same pair of symbols describes two different counts.

What happens with forty sticks? Four full bundles leave zero sticks loose,
so the ones digit is zero. The zero keeps the 4 in the tens place.

In the code, `bundled tens ones` is the total number of sticks. This
calculation even works before we have finished making bundles.
-/

def bundled (tens ones : Nat) : Nat := 10 * tens + ones

example : bundled 2 7 = 27 := rfl

example : bundled 7 2 = 72 := rfl

example : bundled 4 0 = 40 := rfl

/-!
## Regrouping keeps the same count

Suppose there are three bundles and ten loose sticks. We can tie those
ten loose sticks into a fourth bundle, leaving none loose. The count is
forty in either arrangement.

**Why it works.** The old bundles account for thirty sticks. The ten
loose sticks are exactly the ones in the new bundle. No stick entered
or left the tray, so the total does not change. The same reasoning works
with any number of old bundles and any number of extra loose sticks.

**Practice.** Regroup five full bundles and thirteen loose sticks.
What new arrangement do you get? What numeral records it?

**Solution.** Use ten of the thirteen loose sticks to form a sixth
bundle. Three sticks stay loose. Six tens and three ones give 63.
You can check by counting fifty, sixty, then sixty-one, sixty-two,
sixty-three.
-/

theorem regroup (tens ones : Nat) :
    bundled tens (10 + ones) = bundled (tens + 1) ones := by
  unfold bundled
  omega

example : bundled 5 13 = bundled 6 3 := regroup 5 3

/-!
## Comparing two counts

A row of four full bundles has forty sticks. Three bundles with nine
loose sticks have thirty-nine. It takes just one more stick to reach
forty. This comparison explains why the tens digit can settle a
comparison even when the smaller number has more loose sticks.

**Rule.** With fewer than ten loose sticks, a number with fewer tens
is smaller. If the tens agree, compare the loose sticks.

**Why it works.** Fewer than ten loose sticks cannot fill even one more
bundle. A number with fewer tens therefore falls short of the next
multiple of ten. The other number contains at least that many sticks.
When the tens agree, both collections start with the same number of
bundled sticks, and the loose sticks decide which collection is larger.

**Practice.** Put 38, 83, 39 and 40 in increasing order. Which two
comparisons use different tens? Which comparison uses the ones?

**Solution.** The order is 38, 39, 40, 83. The pairs 39 and 40, and
40 and 83, have different tens. For 38 and 39, compare eight and nine
ones. Of these pairs, only 40 and 83 have a gap greater than one.
-/

theorem fewer_tens {a b x y : Nat} (h : a < b) (hx : x < 10) :
    bundled a x < bundled b y := by
  unfold bundled
  omega

theorem compare_same_tens (tens x y : Nat) :
    bundled tens x < bundled tens y ↔ x < y := by
  unfold bundled
  omega

/-!
## Crossing from 99 to 100

Start with nine bundles and nine loose sticks. Add one stick. There
are now ten loose sticks, so make one more bundle. This gives ten tens.
We can group those ten tens into one **hundred**. The numeral 100 has
one hundred, zero remaining tens, and zero ones.

**Practice.** Start with 96. Say the next four counts and describe the
bundles at the end.

**Solution.** The next counts are 97, 98, 99, and 100. At 99 there
are nine tens and nine ones. At the last step the new ten can be
grouped with the other nine tens into one hundred.
-/

theorem successor_of_ninety_nine : bundled 9 9 + 1 = bundled 10 0 := by
  decide

example : bundled 10 0 = 100 := rfl

end MathBooks.NumbersTo100
