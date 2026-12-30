import Std

set_option doc.verso true
set_option doc.verso.suggestions false
set_option warningAsError true

/-!
# Multiplying and Dividing

From equal groups to the lantern show

AItoBit Mathematics Series · Elementary · S3 · Working edition

# Preface

How many lanterns are on the cover? Cover one string with a finger and ask a friend to work out how many are hidden. Did your friend need to see every lantern to be sure?

Now try a different question. If you took them all down and put an equal number on each of four strings, what would the cover look like? Make a sketch. Keep it inside the book and look at it again when you reach the lantern show.

## At the kitchen table

You can start here if you can count, add and subtract to 100. You will need a few things you can move around, such as paper squares, and somewhere to draw. A piece of squared paper will do for the stage near the end.

Try the pictures with a partner. One person makes the groups. The other labels each group and checks that the picture fits the words. Then swap. If you disagree, move the pieces slowly enough for both of you to see what changed.

In this book we write the number of groups first. When you see a multiplication, point to a whole group before you start counting what is in it. For division, decide what you already know. Do you know how many people get a share? Or do you know how much goes into each packet?

## Four stretches of the journey

Chapters 1 to 5 begin with berries, jumps and rows of windows. Get ready to turn your paper sideways. Chapters 6 to 10 ask how you might work out a multiplication fact you have forgotten. A strip of paper can hide one row of an array or split the picture into two familiar pieces.

In Chapters 11 to 15, listen for the difference between sharing something out and making bundles. Pay attention to what happens at the end. There might be just a few things still on the table. Will you keep them, use them or make room for them on a final trip?

In Chapters 16 to 20 you will help at a school fair. Bring your ideas about groups along. The last chapter gives you a job at the door. You will need to count people, seats and supplies, and explain to someone else why your plan will work.

## For the reading partner

Each chapter has four questions to try. A sheet of paper can hide the hint and solution until the child asks to see one. The last question often needs more than a single calculation. Invite the child to make a plan, try it and come back to it on another day.

In a proof, look for the moment when the child can explain why the count works. A correct total may have come from a lucky guess. A drawing can reveal how a child kept track of all the objects and whether any object was counted twice.

The short notebook references in the reading editions lead to formal checks collected after the lessons. The Lean source keeps those checks beside the words they support. There is a guide for adults just before the notebook. You can set that material aside during a first reading.
-/

/-!
# 1. A plate for each guest
-/

namespace S3.Groups

/-!
Three friends are coming for a snack. Get a sheet of paper and draw a plate for each friend. Use little dots for berries. Put some berries on each plate.

Would the friends agree that everyone got the same number? How could you check? Ask a partner to count the plates while you count the berries on just one plate. Listen for the two different things you are counting.

## How many groups? How many in each?

A group is a collection of things we want to count together. On our snack table, the berries on one plate make one group. We call the groups equal when each group has the same number of things.

*Example 1.1.* Ana puts four berries on each of three plates. How many groups does she have? How many berries are on the table?

*Proof.* Touch the rims of the plates. There are three plates, so we have three groups. Point to the berries on each plate and count them. Each time you get four.

Write a four for each plate. Now add $`4+4+4`. The first two plates give eight berries. Four more bring the count to twelve. Ana has three groups of four berries, with twelve berries altogether.

*Lean.* snackTable.
-/

def total : List Nat → Nat
  | [] => 0
  | s :: rest => s + total rest

def allHave (s : Nat) (sizes : List Nat) : Bool :=
  sizes.all (fun n => n == s)

theorem snackTable :
    [4,4,4].length = 3 ∧ allHave 4 [4,4,4] = true ∧
    4 + 4 = 8 ∧ 8 + 4 = 12 ∧ total [4,4,4] = 12 := by
  decide

/-!
*Example 1.2.* Ben has three plates too. He puts three berries on one, four on the next and five on the last. He says, “I have twelve berries, so I have three groups of four.” Is he right?

*Proof.* Add $`3+4+5`. Seven and five make twelve. Ben got the total right. But one plate has only three and another has five. The plates do not have equal groups.

Slide one berry from the plate of five to the plate of three. Look at the plates again. Now each has four. There are still twelve berries.

*Lean.* bensPlates.
-/

theorem bensPlates :
    3 + 4 = 7 ∧ 7 + 5 = 12 ∧
    total [3,4,5] = 12 ∧
    allHave 4 [3,4,5] = false ∧
    3 + 1 = 4 ∧ 4 + 1 = 5 ∧
    total [3,4,5] = total [4,4,4] := by
  decide

/-!
## A short way to keep a record

*Theorem 1.3.* To find the total in equal groups, write the group size once for every group. Add the numbers you wrote.

*Proof.* Start with a clear table and a blank record. The count starts at zero. Put down one group. Write how many things you put down.

Each time another group arrives, write its size again. The number you add to your record is exactly the number of things you put on the table. Keep going until every group has a number on your record. The record counts all the things once, even if you have many groups.

*Lean.* recordTotal.
-/

def copies : Nat → Nat → Nat
  | 0, _ => 0
  | n+1, s => copies n s + s

theorem recordTotal (xs : List Nat) (s : Nat)
    (h : allHave s xs = true) :
    total xs = copies xs.length s := by
  unfold allHave at h
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.all_cons, Bool.and_eq_true,
      beq_iff_eq] at h
    rw [total, h.1, ih h.2, List.length_cons,
      copies, Nat.add_comm]

/-!
*Example 1.4.* Four jars each hold two shells. Put the shells close together in one jar and far apart in another. Does your record need different numbers for those jars?

*Proof.* Count the shells in each jar. There are two each time, even in the jar that looks fuller. Write $`2+2+2+2`. Two jars give four shells and the next two give four more. There are eight shells altogether.

*Lean.* shellJars.
-/

theorem shellJars :
    allHave 2 [2,2,2,2] = true ∧
    2 + 2 = 4 ∧ 4 + 4 = 8 ∧ copies 4 2 = 8 ∧
    total [2,2,2,2] = 8 := by
  decide

/-!
*Figure 1. Three plates of berries.*

Tap each plate once. Count the berries on just one plate. Which number tells how many groups?

## Exercises

*Exercise 1.1.* Draw five kites. Give each kite three bows on its tail. Write the bow count under each kite. How many bows did you draw?

*Hint.* Make sure you wrote a number under the last kite too.

*Solution 1.1.* Each kite gets a three. Add $`3+3+3+3+3`. The first two threes give six. The next two threes give six more. That makes twelve. The last three bring us to fifteen bows.

*Lean.* kites.
-/

theorem kites :
    3 + 3 = 6 ∧ 6 + 6 = 12 ∧
    12 + 3 = 15 ∧ copies 5 3 = 15 := by
  decide

/-!
*Exercise 1.2.* Lee has four bags with two, two, three and two marbles. Which bag could Lee set aside to leave three equal groups? How many marbles would stay?

*Hint.* Find a count that you hear only once.

*Solution 1.2.* Set aside the third bag. It has three marbles. Each of the three bags left has two marbles. Add $`2+2+2` to get six.

*Lean.* marbleBags.
-/

theorem marbleBags :
    [2,2,3,2].eraseIdx 2 = [2,2,2] ∧
    allHave 2 [2,2,2] = true ∧
    total [2,2,2] = 6 := by
  decide

/-!
*Exercise 1.3.* A record says $`5+5+5`. Does it describe five cups of three pencils or three cups of five pencils? Can both stories have the same total?

*Hint.* Count the numbers in the record before you add.

*Solution 1.3.* There are three fives, one for each cup. The record describes three cups of five pencils. The total is fifteen. Five cups of three also give fifteen, but that record needs five threes.

*Lean.* pencils.
-/

theorem pencils :
    [5,5,5].length = 3 ∧ [3,3,3,3,3].length = 5 ∧
    copies 3 5 = 15 ∧ copies 5 3 = 15 := by
  decide

/-!
*Exercise 1.4.* A baker has three trays. The first holds two buns. The second holds six. A cloth hides the last tray. The baker moves two buns from the second tray to the first. All three trays now have equal groups. What was under the cloth? How many buns were there before the move?

*Hint.* Draw only the two trays you can see. Move the buns on your drawing. Leave the cloth alone.

*Solution 1.4.* Two more on the first tray make four. Six on the second tray split into two to move and four to stay. The covered tray must hold four too. The baker never touched it. At the start the trays held two, six and four buns. Add them to get twelve. Check by counting three fours after the move.

*Lean.* baker.
-/

theorem baker (size hidden : Nat)
    (same : allHave size [2+2,6-2,hidden] = true) :
    hidden = 4 ∧ total [2,6,hidden] = 12 ∧
    copies 3 4 = 12 := by
  simp [allHave] at same
  have h : hidden = 4 := by omega
  subst hidden
  decide


/-!
# 2. A trail of equal jumps

Put a toy rabbit at zero on a number line. You can draw the line on a strip of paper. Give each small step its own space. Leave room for the rabbit to reach twenty.

Try a jump that takes the rabbit over several spaces at once. Draw an arch from the starting mark to the landing mark. For the next jump use just as many spaces. Say the landing numbers aloud. We call this skip counting.

## How far each time?

*Example 2.1.* Rabbit makes four jumps. Each jump is three spaces long. Where does Rabbit land each time?

*Proof.* Start at zero. Move three spaces and say “three.” Move three more and say “six.” The third jump takes you to nine. The fourth takes you to twelve.

Read just the landing numbers. Three, six, nine, twelve. You said four numbers for four jumps. Zero was the place to get ready. It was not a landing.

*Lean.* rabbitJumps.
-/

def stops : Nat → Nat → List Nat
  | 0, _ => []
  | n+1, size =>
    stops n size ++ [copies (n+1) size]

theorem rabbitJumps :
    stops 4 3 = [3,6,9,12] ∧
    (stops 4 3).length = 4 ∧ copies 4 3 = 12 := by
  decide

/-!
## Read the times sign

The sign $`\times` means “times.” It gives us a short way to write about equal groups. The first number tells how many groups. The second tells how many things in each group. For jumps, the first number tells how many jumps. The second tells how far each time.

*Example 2.2.* Which multiplication tells Rabbit's story? Read $`4\times3` and $`3\times4` aloud. Draw both trips.

*Proof.* Read $`4\times3` as “four groups of three.” Rabbit made four jumps of three. The addition is $`3+3+3+3=12`. Write $`4\times3=12`.

For $`3\times4`, draw three jumps of four instead. The landings are four, eight and twelve. That trip ends at twelve too. Only the first drawing has four arches, so that is Rabbit's trip.

*Lean.* rabbitOrder.
-/

theorem rabbitOrder :
    4 * 3 = 12 ∧ 3 + 3 + 3 + 3 = 12 ∧
    stops 3 4 = [4,8,12] ∧ 3 * 4 = 12 ∧
    (stops 3 4).length ≠ 4 := by
  decide

/-!
*Theorem 2.3.* Start at zero and make equal jumps to the right. The number of jumps times the size of each jump tells where you finish.

*Proof.* Imagine a small pile of counters for each jump. Put one counter in each space you cross. Every pile has the same size because the jumps are equal.

Before the first jump you are at zero. Each new jump adds one pile to the count. It also takes you that many spaces farther along the line. The count and your place on the line grow together. After the last jump, counting the equal piles gives your finishing number.

*Lean.* jumpCount, jumpProduct.
-/

theorem jumpCount (n size : Nat) :
    (stops n size).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [stops, ih]

theorem jumpProduct (n size : Nat) :
    copies n size = n * size := by
  induction n with
  | zero => simp [copies]
  | succ n ih =>
    rw [copies, ih, Nat.succ_mul]

/-!
## Keep your place

*Example 2.4.* Kit has six bags with two apples in each. She skip counts by twos and stops at ten. Did she count every bag?

*Proof.* Touch a new bag as you say each number. Two, four, six, eight, ten. Your finger is on the fifth bag. Touch the last bag and say “twelve.” There are six groups of two apples. The record is $`6\times2=12`.

*Lean.* lastBag.
-/

theorem lastBag :
    stops 5 2 = [2,4,6,8,10] ∧
    (stops 5 2).length = 5 ∧
    stops 6 2 = [2,4,6,8,10,12] ∧
    6 * 2 = 12 := by
  decide

/-!
Try this with a partner. One person taps once for each bag. The other person says a landing number with each tap. Swap jobs. Can you say the last number at just the right time? If you lose your place, try using one finger to follow the bags and a different finger to follow the line.

*Figure 2. Rabbit jumps by threes.*

Start at zero and trace the four arches. Say the number where each jump ends.

## Exercises

*Exercise 2.1.* A train makes five jumps of four spaces from zero. Write its multiplication and call out all the landings.

*Hint.* Draw five arches. Check the size of each one with four small steps.

*Solution 2.1.* The jumps land on four, eight, twelve, sixteen and twenty. The five goes first because it counts the jumps. Write $`5\times4=20`.

*Lean.* trainStops.
-/

theorem trainStops :
    stops 5 4 = [4,8,12,16,20] ∧
    5 * 4 = 20 := by
  decide

/-!
*Exercise 2.2.* A sign reads $`2\times7`. Pat draws seven little bags holding two beans each. Fix the drawing without changing the number of beans.

*Hint.* Circle the first number on the sign. How many bags should you draw?

*Solution 2.2.* Pat drew seven groups of two, or $`7\times2`. Draw two bags instead. Put seven beans in each. Both pictures have fourteen beans. The new one tells the story on the sign.

*Lean.* beanBags.
-/

theorem beanBags :
    copies 7 2 = 14 ∧ copies 2 7 = 14 ∧
    7 * 2 = 14 ∧ 2 * 7 = 14 := by
  decide

/-!
*Exercise 2.3.* Find and fix the slip in this count by threes. “Three, six, nine, eleven, fifteen.”

*Hint.* Take three small steps after nine.

*Solution 2.3.* After nine come ten, eleven and twelve. Eleven is only two spaces past nine. The fourth landing should be twelve. Three more spaces reach fifteen. The corrected count is three, six, nine, twelve, fifteen.

*Lean.* fixSlip.
-/

theorem fixSlip :
    9 + 2 = 11 ∧ 9 + 3 = 12 ∧ 12 + 3 = 15 ∧
    stops 5 3 = [3,6,9,12,15] := by
  decide

/-!
*Exercise 2.4.* A sandy beach has two sets of footprints. Hare takes jumps of three spaces. Fox takes jumps of four. Both start at zero and keep going until each has landed on twelve. A wave washes away the names beside the tracks. You can still see a print at eight and a print at nine. Which animal made each print? Where did both animals leave a landing print?

*Hint.* Make two lines of landing numbers. Run a finger along each line and look for a number on both.

*Solution 2.4.* Hare lands at three, six, nine and twelve. Fox lands at four, eight and twelve. The print at eight belongs to Fox. The one at nine belongs to Hare. Only twelve appears on both lists. At that spot Hare made a fourth landing and Fox made a third.

*Lean.* sandyTracks.
-/

theorem sandyTracks :
    8 ∈ stops 3 4 ∧ 8 ∉ stops 4 3 ∧
    9 ∈ stops 4 3 ∧ 9 ∉ stops 3 4 ∧
    ∀ p, p ∈ stops 4 3 ∧ p ∈ stops 3 4 ↔ p = 12 := by
  rw [rabbitJumps.1, rabbitOrder.2.2.1]
  simp
  omega

/-!
# 3. Turn the window around

Look for things that sit in straight lines. You might see tiles on a wall, seats in a hall or little panes of glass in a window. Pick one corner. Can you trace a line of things across from that corner? Can you trace a line down from the same corner?

Draw a dot for each thing you see. Try turning the paper a quarter of a turn. What looks different? What stayed the same?

## Rows go across

We call a neat rectangle of objects an array. Each row goes across. Each column goes down. The objects line up in both directions, with one object in every place. We read an array by rows, using the number of rows first and the number in each row second.

*Example 3.1.* A window has three rows of panes. Each row has five panes. How many panes will the window cleaner wash?

*Proof.* Run your finger across the top row. Count five panes. Now count five across the middle and five across the bottom. Use one jump of five for each row. The jumps land on five, ten and fifteen. The cleaner will wash fifteen panes. Write $`3\times5=15`.

Look down the left edge of the window. There are three panes in that first column. You can trace five columns like it, one starting at each pane in the top row.

*Lean.* windowPanes.
-/

def rowsOf (r c : Nat) := List.replicate r c

theorem windowPanes :
    rowsOf 3 5 = [5,5,5] ∧
    rowsOf 5 3 = [3,3,3,3,3] ∧
    stops 3 5 = [5,10,15] ∧ 3 * 5 = 15 := by
  decide

/-!
## A quarter turn

*Theorem 3.2.* Turn a rectangular array a quarter turn. The columns become rows. Reading the two numbers in the opposite order gives the same total.

*Proof.* Trace one column with a colored pencil. Turn the paper so that your colored line runs across the page. Every old column now runs across, making one new row. Each object stays on the paper and belongs to one new row.

Counting the rows before the turn counts every object once. Counting the rows after the turn also counts every object once. That is why we can swap the two numbers in a multiplication and keep the same total.

*Lean.* arrayTotal, turnArray.
-/

theorem arrayTotal (r c : Nat) :
    total (rowsOf r c) = r * c := by
  unfold rowsOf
  induction r with
  | zero => simp [total]
  | succ r ih =>
    rw [List.replicate_succ, total, ih,
      Nat.succ_mul, Nat.add_comm]

theorem turnArray (r c : Nat) :
    total (rowsOf r c) = total (rowsOf c r) ∧
    r * c = c * r := by
  rw [arrayTotal, arrayTotal]
  exact ⟨Nat.mul_comm _ _, Nat.mul_comm _ _⟩

/-!
*Example 3.3.* Turn the drawing of the window. What multiplication do you see now?

*Proof.* The five columns have become five rows. Each new row has three panes. Count by threes. Three, six, nine, twelve, fifteen. Write $`5\times3=15`. Put the two records together. We have $`3\times5=5\times3`. One drawing lets us check two multiplication facts.

*Lean.* turnedWindow.
-/

theorem turnedWindow :
    stops 5 3 = [3,6,9,12,15] ∧
    5 * 3 = 15 ∧ 3 * 5 = 5 * 3 := by
  decide

/-!
## A gap in a row

*Example 3.4.* A sticker sheet has room for three rows of four stars. The top two rows are full. There are only three stars in the last row. Can you use $`3\times4` to count the stars that are there?

*Proof.* Three fours count twelve places for stars. One of those places is empty. Count the stars as $`4+4+3`. That makes eleven stars. Check by filling the empty place in your mind. Eleven and one make twelve. The full array helps us see exactly what is missing.

*Lean.* stickerSheet.
-/

theorem stickerSheet :
    3 * 4 = 12 ∧ total [4,4,3] = 11 ∧
    11 + 1 = 12 ∧ total [4,4,3] ≠ 3 * 4 := by
  decide

/-!
*Figure 3. A window turns.*

Find the yellow column on the left. Follow it through the turn. Which row is yellow now?

## Exercises

*Exercise 3.1.* Draw two rows of six dots. Turn the page. How many rows can you see now? Write a multiplication for each view.

*Hint.* Put a little mark beside the start of each row.

*Solution 3.1.* Before the turn you see two rows of six, so $`2\times6=12`. After the turn there are six rows of two, so $`6\times2=12`. The twelve dots never left the page.

*Lean.* dotViews.
-/

theorem dotViews :
    total (rowsOf 2 6) = 12 ∧
    total (rowsOf 6 2) = 12 ∧
    2 * 6 = 12 ∧ 6 * 2 = 12 := by
  decide

/-!
*Exercise 3.2.* A picture shows four rows with four ladybugs in each. Max says, “If I turn the page, I will get a different multiplication.” Will he?

*Hint.* How many columns does the picture have?

*Solution 3.2.* There are four columns with four ladybugs in each. When Max turns the page he gets four rows of four again. Both views give $`4\times4=16`. This array is a square.

*Lean.* squarePicture.
-/

theorem squarePicture :
    rowsOf 4 4 = [4,4,4,4] ∧
    total (rowsOf 4 4) = 16 ∧ 4 * 4 = 16 := by
  decide

/-!
*Exercise 3.3.* Three rows of toy cars have eight cars in each. Cover the bottom row with a strip of paper. How many cars are showing? How many are there in all?

*Hint.* Find the total for the two rows you can see. Then include the hidden row.

*Solution 3.3.* Two eights make sixteen cars showing. Eight more are under the paper. Sixteen and eight make twenty-four. That agrees with $`3\times8=24`.

*Lean.* toyCars.
-/

theorem toyCars :
    2 * 8 = 16 ∧ 16 + 8 = 24 ∧
    3 * 8 = 24 := by
  decide

/-!
*Exercise 3.4.* Draw four rows of five square tiles. Color only the tiles along the outside edge. Noor counts five across the top, five across the bottom, four down the left and four down the right. She gets eighteen. Is that how many tiles she colored?

*Hint.* Put a dot on each tile as you count it Noor's way. Check the corners.

*Solution 3.4.* Each corner gets two dots. Noor counted it once along a row and once down a column. The four corners give four extra counts. Try counting by rows instead. The top and bottom rows each have five colored tiles. Each middle row has just two, one at each end. So $`5+2+2+5=14`. Check with the four extra counts. Fourteen and four make eighteen.

*Lean.* cornerOvercount, borderTiles.
-/

theorem cornerOvercount (h w : Nat) :
    (w+2)+(w+2)+(h+2)+(h+2) =
    (w+2)+(w+2)+h+h+4 := by
  omega

theorem borderTiles :
    5 + 5 + 4 + 4 = 18 ∧
    total [5,2,2,5] = 14 ∧
    14 + 4 = 18 ∧ 14 ≠ 18 := by
  decide


/-!
# 4. Empty baskets and single baskets

Set up a pretend fruit stand. Fold some paper into baskets or draw circles for them. Use yellow counters for lemons. Take turns being the shopkeeper and the customer.

The customer has two jobs. First say how many baskets you want. Then say how many lemons should go in each basket. The shopkeeper should listen carefully, make the order and count the lemons. Try asking for an empty basket. What will your partner hand you?

## Where is the zero?

*Example 4.1.* Dan asks for four baskets with zero lemons in each. Eve asks for zero baskets with four lemons in each. How many lemons does each customer get? How many baskets?

*Proof.* The shopkeeper gives Dan four empty baskets. Count the lemons in them with $`0+0+0+0=0`. Dan gets four baskets and no lemons. His order is $`4\times0=0`.

For Eve, the shopkeeper gets out no baskets at all. There is nowhere to put a group of four. Eve gets no baskets and no lemons. Her order is $`0\times4=0`. The lemon counts match. The basket counts are different.

*Lean.* twoOrders.
-/

theorem twoOrders :
    (rowsOf 4 0).length = 4 ∧
    (rowsOf 0 4).length = 0 ∧
    total [0,0,0,0] = 0 ∧ total [] = 0 ∧
    4 * 0 = 0 ∧ 0 * 4 = 0 := by
  decide

/-!
*Theorem 4.2.* A multiplication with zero in either place gives zero.

*Proof.* When the first number is zero, there are no groups to count. The total starts at zero and stays there.

When the second number is zero, each group is empty. Start with no objects. Put down an empty group. You still have no objects. Put down as many empty groups as you like. Every time you add zero, the count stays at zero.

*Lean.* emptyGroups, zeroRule.
-/

theorem emptyGroups (n : Nat) :
    total (rowsOf n 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change total (0 :: rowsOf n 0) = 0
    rw [total, ih]

theorem zeroRule (n : Nat) :
    0 * n = 0 ∧ n * 0 = 0 := by
  rw [← arrayTotal n 0, emptyGroups]
  simp

/-!
## Where is the one?

*Example 4.3.* Put four lemons into one basket. Now keep the lemons but pack one in each of four baskets. Write both orders.

*Proof.* The first order is one group of four. You have $`1\times4=4` lemons. In the second order you have four groups of one. Count $`1+1+1+1=4`. That gives $`4\times1=4`. You still have four lemons to hand over, though you need more baskets.

*Lean.* lemonOrders.
-/

theorem lemonOrders :
    rowsOf 1 4 = [4] ∧ total [4] = 4 ∧
    rowsOf 4 1 = [1,1,1,1] ∧
    total [1,1,1,1] = 4 ∧
    1 * 4 = 4 ∧ 4 * 1 = 4 ∧ 1 < 4 := by
  decide

/-!
*Theorem 4.4.* When you multiply a counting number by one, you get that number. The rule also works with zero and when the one comes first.

*Proof.* With one group, count just what is in that group. Its size is the answer, even for an empty group.

With one thing in each group, match the things to the groups. Every group has one partner. Each time you set out another group, you add exactly one thing. So the two counts grow together, starting at zero. The number of things is the number of groups.

*Lean.* singleBasket, oneEach, oneRule.
-/

theorem singleBasket (n : Nat) :
    total (rowsOf 1 n) = n := by
  change n + 0 = n
  rfl

theorem oneEach (n : Nat) :
    copies n 1 = n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [copies, ih]

theorem oneRule (n : Nat) :
    1 * n = n ∧ n * 1 = n := by
  rw [← arrayTotal 1 n, ← jumpProduct n 1]
  exact ⟨singleBasket n, oneEach n⟩

/-!
Try giving an order without speaking. Draw a card for the number of baskets and a card for the number of lemons in each. Put them on either side of a times sign. Ask your partner to make the order. Now swap the cards. Which things will you have to move? Which things can stay on the counter?

*Figure 4. Counting baskets and lemons.*

Count the baskets first, then the lemons in each. Which two orders use the same number of lemons?

## Exercises

*Exercise 4.1.* A bus has nine seats. There are zero children in each seat. A child says, “I counted nine!” What might the child have counted? Write a multiplication for the number of children.

*Hint.* Touch a seat. Is the seat itself a child?

*Solution 4.1.* Nine counts the seats. Each seat gives a group with zero children. The number of children is $`9\times0=0`.

*Lean.* busSeats.
-/

theorem busSeats :
    (rowsOf 9 0).length = 9 ∧
    total (rowsOf 9 0) = 0 ∧ 9 * 0 = 0 := by
  decide

/-!
*Exercise 4.2.* Two price tags read $`6+1` and $`6\times1`. Are the prices the same? Show the prices with toy coins.

*Hint.* For the first tag, put down six coins and add a coin. For the second tag, make six groups.

*Solution 4.2.* Adding one makes seven. Six groups of one give six coins. The first price is one coin more. Check the sign before you pay.

*Lean.* priceTags.
-/

theorem priceTags :
    6 + 1 = 7 ∧ copies 6 1 = 6 ∧
    6 * 1 = 6 ∧ 6 * 1 + 1 = 6 + 1 := by
  decide

/-!
*Exercise 4.3.* A box holds one pencil. You get one box like it each day for twelve days. How many pencils do you get? What if each box is empty?

*Hint.* Use twelve groups for both questions.

*Solution 4.3.* A pencil each day gives $`12\times1=12` pencils. With empty boxes the count is $`12\times0=0` pencils. Count the boxes separately. There are twelve in either story.

*Lean.* pencilDays.
-/

theorem pencilDays :
    12 * 1 = 12 ∧ 12 * 0 = 0 ∧
    (rowsOf 12 1).length = 12 ∧
    (rowsOf 12 0).length = 12 := by
  decide

/-!
*Exercise 4.4.* Make three number cards showing zero, one and seven. Pick two different cards and put a times sign between them. You may swap their places. Find every way to get seven. Find every way to get zero. How can you tell you have checked all the choices?

*Hint.* Sort your records by the first card. For each start, try both cards still on the table.

*Solution 4.4.* Start with zero. Both $`0\times1` and $`0\times7` give zero. Start with one. You get $`1\times0=0` or $`1\times7=7`. Start with seven. You get $`7\times0=0` or $`7\times1=7`. That is two ways to get seven and four ways to get zero. Each starting card got a turn with both other cards.

*Lean.* cardOutcomes.
-/

def cardScores : List Nat :=
  [0*1, 0*7, 1*0, 1*7, 7*0, 7*1]

theorem cardOutcomes :
    cardScores = [0,0,0,7,0,7] ∧
    cardScores.count 7 = 2 ∧
    cardScores.count 0 = 4 := by
  decide


/-!
# 5. Twos, fives and tens

Put two paper socks on a washing line. Add another pair. Each time you add a pair, say how many socks are on the line. Now put the socks away and draw an outline of your hand. Count the thumb as a finger in our handprint game.

A number we multiply is called a factor. In this chapter look for the factors two, five and ten. Can you find something in your room that would help you count by one of those numbers?

## Twos come in pairs

*Example 5.1.* Seven pairs of twins are lining up for a photograph. The twins in each pair stand together. How many children are in the photograph?

*Proof.* Count the seven pairs by twos. Two, four, six, eight, ten, twelve, fourteen. Seven groups of two children give $`7\times2=14`.

Try a different picture. One child from each pair stands in front. The other stands just behind. Now there are two rows of seven children. Double seven is fourteen too.

*Lean.* twins.
-/

theorem twins :
    stops 7 2 = [2,4,6,8,10,12,14] ∧
    7 * 2 = 14 ∧ 2 * 7 = 14 ∧ 7 + 7 = 14 := by
  decide

/-!
*Theorem 5.2.* Counting any number of pairs gives the same total as doubling the number of pairs.

*Proof.* Make a row with one partner from each pair. Make another row with all the other partners. Every pair puts one in each row. Each row is as long as the number of pairs. Adding the two equal rows gives the double. Every partner has a place, so this also counts all the pairs by twos.

*Lean.* countPairs.
-/

theorem countPairs (n : Nat) :
    n * 2 = n + n ∧ 2 * n = n + n := by
  have a : n * 2 = n + n := by omega
  rw [Nat.mul_comm 2 n]
  exact ⟨a,a⟩

/-!
## Making tens with handprints

*Example 5.3.* A poster has six paper handprints, with five fingers on each. How many fingers are there?

*Proof.* Point to each print as you count by fives. Five, ten, fifteen, twenty, twenty-five, thirty. That gives $`6\times5=30`.

Now put a loop around every two handprints. Five and five make ten fingers in a loop. You can see three loops. Count ten, twenty, thirty. That gives $`3\times10=30`. Which way did you like better?

*Lean.* handPoster.
-/

theorem handPoster :
    stops 6 5 = [5,10,15,20,25,30] ∧
    6 * 5 = 30 ∧ 5 + 5 = 10 ∧
    3 * 2 = 6 ∧ stops 3 10 = [10,20,30] ∧
    3 * 10 = 30 := by
  decide

/-!
*Theorem 5.4.* Two groups of five make one group of ten. When counting by fives you can count ten for each pair of groups. If one group is left over, add five more.

*Proof.* Start with no pairs. There is nothing to count yet. Put down a pair of handprints. Its first hand adds five fingers and its second adds five more. The pair adds ten.

Every new pair adds another ten, so counting pairs by tens keeps track of all the fingers in those pairs. If one handprint sits outside the pairs, none of its fingers have been counted yet. Add just its five fingers to finish.

*Lean.* pairedFives, spareFive.
-/

theorem pairedFives (pairs : Nat) :
    (pairs * 2) * 5 = pairs * 10 := by
  rw [Nat.mul_assoc]

theorem spareFive (pairs : Nat) :
    (pairs * 2 + 1) * 5 = pairs * 10 + 5 := by
  rw [Nat.succ_mul, pairedFives]

/-!
Play a clapping game. Lay some paper hands on a desk. Tap each handprint and say the running count by fives. Ask a friend to clap after every pair of taps. Listen to the numbers you say on the claps. Now cover the handprints. Can you remember the last number you said? Was there a clap on that number?

*Figure 5. Handprints in pairs.*

Touch one handprint at a time and count by fives. Now touch one loop at a time and count by tens.

## Exercises

*Exercise 5.1.* Eight bicycles are parked outside school. Each has two wheels. Count the wheels by doubling. Check by counting in twos.

*Hint.* Imagine the front wheels in one line and the back wheels in another.

*Solution 5.1.* Eight front wheels and eight back wheels make sixteen. The count by twos goes two, four, six, eight, ten, twelve, fourteen, sixteen. Both ways give $`8\times2=16`.

*Lean.* wheels.
-/

theorem wheels :
    8 + 8 = 16 ∧ 8 * 2 = 16 ∧
    stops 8 2 = [2,4,6,8,10,12,14,16] := by
  decide

/-!
*Exercise 5.2.* Five jars each hold ten buttons. Ten bags each hold five buttons. Which collection has more buttons?

*Hint.* Think of the quarter turn from Chapter 3.

*Solution 5.2.* Five tens give fifty. Ten fives also give fifty. Write $`5\times10=10\times5`. The totals are equal. There are more bags, but each holds fewer buttons.

*Lean.* buttons.
-/

theorem buttons :
    5 * 10 = 50 ∧ 10 * 5 = 50 ∧
    5 * 10 = 10 * 5 ∧ 5 < 10 := by
  decide

/-!
*Exercise 5.3.* Zara has seven strips of five stickers each. She counts three pairs of strips and writes thirty. What did she miss?

*Hint.* Put two strips in each pair. Check how many strips those pairs use.

*Solution 5.3.* Three pairs use six strips. The seven strips leave one strip on its own. The pairs give thirty stickers. Add five for the last strip to get thirty-five. So $`7\times5=35`.

*Lean.* strips.
-/

theorem strips :
    3 * 2 = 6 ∧ 6 + 1 = 7 ∧
    3 * 10 = 30 ∧ 30 + 5 = 35 ∧ 7 * 5 = 35 := by
  decide

/-!
*Exercise 5.4.* A puppet maker has painted forty-five fingers on paper handprints. Each print has five fingers. She joins the prints in pairs for her puppets. She keeps pairing them until she cannot make another pair. How many puppets get two hands? Is there a spare hand?

*Hint.* Count the fingers for each puppet by tens. Stop before your next ten would be too many.

*Solution 5.4.* Count ten, twenty, thirty, forty. That gives hands for four puppets. A fifth puppet would need fifty fingers in all. Only five fingers are left after forty, so there is one spare hand. Check by counting the paper hands. Four pairs and one spare give nine hands. Nine fives give forty-five fingers.

*Lean.* puppetHands, puppetCheck.
-/

theorem puppetHands (pairs spare : Nat)
    (done : spare < 2)
    (paint : pairs * 10 + spare * 5 = 45) :
    pairs = 4 ∧ spare = 1 := by
  omega

theorem puppetCheck :
    stops 4 10 = [10,20,30,40] ∧
    5 * 10 = 50 ∧ 40 + 5 = 45 ∧
    4 * 2 + 1 = 9 ∧ 9 * 5 = 45 := by
  decide

end S3.Groups

/-!
# 6. A stamp sheet in two pieces
-/

namespace S3.Products

/-!
## Two rows and one more

Milo likes to collect stamps. He keeps them in straight rows with no empty spaces. His sister has a trick for counting them. She slides the edge of a postcard between two rows. Then she asks, “Which part can you count in a hurry?”

Try her trick with a drawing. Use little squares for stamps. Leave just enough space between rows to draw a line. In a number sentence such as $`3\times7`, read the first number as the number of rows. The second number tells how many stamps are in each row.

Play with a partner. Have your partner close their eyes while you choose a place for the edge. When they open their eyes, ask them to tell you which part to count first. Would you start with the same part?

*Example 6.1.* Three rows of stamps have seven in each row. Slide the postcard under the second row. How many stamps are on the sheet?

*Proof.* Start with the two rows above the edge. Seven and seven make fourteen. The row below the edge has seven more.

$$`2\times7=14`

$$`14+7=21`

Count the rows again. Two above and one below make three. Together they give $`3\times7=21`. The edge helped us see an easy pair of rows.

*Lean.* firstPair, thirdRow.
-/

theorem firstPair :
    7 + 7 = 14 ∧ 2 * 7 = 14 := by
  decide

theorem thirdRow :
    2 + 1 = 3 ∧ 14 + 7 = 21 ∧
    3 * 7 = 21 := by
  decide

/-!
## Two ways to see six rows

*Example 6.2.* Milo finds a full sheet with six rows of seven. He puts the edge of the postcard halfway down the sheet. How many stamps are on each side? How many altogether?

*Proof.* Count three rows above the edge. You know from the smaller sheet that they hold 21 stamps. Three more rows below the edge hold another 21. Add the tens and then the ones.

$$`20+20=40\qquad 1+1=2`

That gives $`21+21=42`. So six rows of seven hold 42 stamps.

*Lean.* stampParts, fullSheet.
-/

theorem stampParts :
    3 + 3 = 6 ∧ 3 * 7 = 21 ∧
    20 + 20 = 40 ∧ 1 + 1 = 2 := by
  decide

theorem fullSheet :
    40 + 2 = 42 ∧ 21 + 21 = 42 ∧
    6 * 7 = 42 := by
  decide

/-!
*Example 6.3.* Slide the edge down to just above the last row. Can you still find 42 stamps?

*Proof.* Now you see five rows together. Five rows of seven make 35. One last row of seven brings the count to 42. The new cut gives $`35+7=42`. Compare that with $`21+21=42`. Point to each of the six rows just once as you check each way.

*Lean.* fiveThenOne.
-/

theorem fiveThenOne :
    5 + 1 = 6 ∧ 5 * 7 = 35 ∧
    35 + 7 = 42 ∧ 35 + 7 = 21 + 21 := by
  decide

/-!
## Choose your own cut

*Theorem 6.4.* You can split an array between any two rows and add the two counts. To find three rows, try two rows and one more. To find six rows, try two sets of three or five rows and one more.

*Proof.* Run your finger along each row above your line. Then do the same below. Every row belongs to one part. No stamp sits on the line, so none gets missed or counted twice. Each row still has the same number of stamps. That is why adding the two counts gives the whole sheet.

*Lean.* splitRows, threeRows, sixRows.
-/

theorem splitRows (top bottom size : Nat) :
    (top + bottom) * size =
      top * size + bottom * size := by
  exact Nat.add_mul _ _ _

theorem threeRows (size : Nat) :
    3 * size = 2 * size + size := by
  omega

theorem sixRows (size : Nat) :
    6 * size = 3 * size + 3 * size ∧
    6 * size = 5 * size + size := by
  omega

/-!
*Figure 6. A cut between rows.*

Run your finger along the dotted line. How many rows are on each side? Try a different cut.

## Exercises

*Exercise 6.1.* A baker puts eight rolls on each of three shelves. How many rolls can you count on the top two shelves? Finish the count.

*Hint.* Double eight. Save one shelf for last.

*Solution 6.1.* The first two shelves hold $`2\times8=16` rolls. The last shelf adds eight, so $`16+8=24`. All three shelves hold 24 rolls.

*Lean.* breadShelves.
-/

theorem breadShelves :
    2 * 8 = 16 ∧ 16 + 8 = 24 ∧
    3 * 8 = 24 := by
  decide

/-!
*Exercise 6.2.* Show two ways to count six rows of four chairs.

*Hint.* Try a line under row three. Then try one under row five.

*Solution 6.2.* Three rows of four make twelve. Two such parts give $`12+12=24`. Five rows of four make twenty. Add the last four to get $`20+4=24` chairs again.

*Lean.* chairRows.
-/

theorem chairRows :
    3 * 4 = 12 ∧ 12 + 12 = 24 ∧
    5 * 4 = 20 ∧ 20 + 4 = 24 ∧
    6 * 4 = 24 := by
  decide

/-!
*Exercise 6.3.* Kim draws three rows of nine dots. She writes $`18+1=19` to count them. What did she add by mistake?

*Hint.* Is the last thing she needs one dot or one row?

*Solution 6.3.* Two rows of nine do give eighteen. Kim added one dot. She needs one whole row of nine. The count is $`18+9=27` dots.

*Lean.* lastRow.
-/

theorem lastRow :
    2 * 9 = 18 ∧ 18 + 1 = 19 ∧
    18 + 9 = 27 ∧ 3 * 9 = 27 := by
  decide

/-!
*Exercise 6.4.* A wall has six rows of five tiles. Draw one line between rows. The piece above the line must have ten more tiles than the piece below it. Where should your line go? Can another line work?

*Hint.* Start in the middle. Move the line down one row and look at both pieces.

*Solution 6.4.* A middle line gives fifteen tiles on each side. Move it down one row. The top gains five and the bottom loses five. Four rows above give twenty tiles. Two below give ten. The gap is ten, just right!

A higher line gives the top at most fifteen tiles and the bottom at least fifteen. A lower line gives 25 above and five below. Only the line under row four works.

*Lean.* tileCut, onlyTileCut.
-/

theorem tileCut :
    3 * 5 = 15 ∧ 4 * 5 = 20 ∧ 2 * 5 = 10 ∧
    20 - 10 = 10 ∧ 5 * 5 = 25 ∧ 1 * 5 = 5 := by
  decide

theorem onlyTileCut (top bottom : Nat)
    (rows : top + bottom = 6) :
    top * 5 = bottom * 5 + 10 ↔ top = 4 := by
  omega

/-!
# 7. How many times did you double?

## A school of paper fish

Cut a narrow strip of paper. Draw three little fish swimming across it. Now imagine a copy machine with a very special button. When you press it, the machine makes one copy of every strip you have. You get to keep the old strips too.

We call this doubling. Before you press the button, put one hand over the whole group you want to double. After you press, make sure you have a partner for each old strip.

Pick a color for the old fish and another color for the new ones. Can you point to a pair of matching fish? Check the fish at the far end of each strip too. Which way are they swimming?

*Example 7.1.* Start with your strip of three fish. Press the button twice. How many fish will you see?

*Proof.* The first press gives you two strips. Each has three fish. Count $`3+3=6` fish.

Now copy both strips. Put the two new strips below the old ones. That makes four strips. There are six fish on the old ones and six on the new ones.

$$`6+6=12\qquad 4\times3=12`

Two presses took you from one strip to two and then to four.

*Lean.* firstPress, secondPress.
-/

theorem firstPress :
    1 + 1 = 2 ∧ 3 + 3 = 6 ∧ 2 * 3 = 6 := by
  decide

theorem secondPress :
    2 + 2 = 4 ∧ 6 + 6 = 12 ∧ 4 * 3 = 12 := by
  decide

/-!
*Example 7.2.* Give the button one more press. How many strips and how many fish will you have now?

*Proof.* Cover the four strips with your hand. All four go into the machine together. You get four more. That makes eight strips. The twelve old fish get twelve partners, so there are $`12+12=24` fish.

Read the fish counts out loud, starting before the first press. Three, six, twelve, twenty-four. The last count tells us $`8\times3=24`.

*Lean.* thirdPress.
-/

theorem thirdPress :
    4 + 4 = 8 ∧ 12 + 12 = 24 ∧
    8 * 3 = 24 := by
  decide

/-!
## Keep the groups in sight

*Theorem 7.3.* Start with one group of any size. Double the whole collection twice to count four groups. Double the whole collection three times to count eight groups.

*Proof.* Imagine drawing a loop around each group. When you double, every loop gets a matching loop. The number of loops goes from one to two, then to four, then to eight. The number inside each loop stays the same. At each step every old object gets one partner. So doubling the count of objects gives exactly the new total.

*Lean.* copyPairs, fourCopies, eightCopies.
-/

theorem copyPairs (groups size : Nat) :
    (groups + groups) * size =
      groups * size + groups * size := by
  exact splitRows _ _ _

theorem fourCopies (size : Nat) :
    4 * size = 2 * size + 2 * size := by
  omega

theorem eightCopies (size : Nat) :
    8 * size = 4 * size + 4 * size := by
  omega

/-!
*Example 7.4.* Find $`8\times6` without drawing any fish. Keep track on your fingers. Raise one finger each time you double.

*Proof.* Start at six with no fingers up. First finger, six and six make twelve. Second finger, twelve and twelve make 24. Third finger, 24 and 24 make 48.

You can check the last double in pieces. Twenty and twenty make forty. Four and four make eight. Put the pieces together to get 48 again. Eight groups of six make 48.

*Lean.* fingerDoubles, lastDouble.
-/

theorem fingerDoubles :
    6 + 6 = 12 ∧ 12 + 12 = 24 ∧
    24 + 24 = 48 ∧ 8 * 6 = 48 := by
  decide

theorem lastDouble :
    20 + 20 = 40 ∧ 4 + 4 = 8 ∧
    40 + 8 = 48 := by
  decide

/-!
*Figure 7. The fish copy machine.*

Start at the left. At each arrow, match every strip with a new strip. Say the fish counts out loud.

## Exercises

*Exercise 7.1.* Four kids each pick nine cherries. Count all the cherries by doubling. Tell what each double counts.

*Hint.* First think about just two kids.

*Solution 7.1.* Nine and nine make eighteen cherries for two kids. Double eighteen to get 36 cherries for four kids. So $`4\times9=36`.

*Lean.* cherryPickers.
-/

theorem cherryPickers :
    9 + 9 = 18 ∧ 18 + 18 = 36 ∧
    4 * 9 = 36 := by
  decide

/-!
*Exercise 7.2.* Jo wants eight bags of five marbles. She doubles five to get ten, doubles ten to get twenty and stops. What is missing?

*Hint.* Ask how many bags her twenty marbles fill.

*Solution 7.2.* Jo has counted four bags, since $`4\times5=20`. She needs four more bags. One more double makes $`20+20=40`. Eight bags hold forty marbles.

*Lean.* marbleBags.
-/

theorem marbleBags :
    5 + 5 = 10 ∧ 10 + 10 = 20 ∧
    4 * 5 = 20 ∧ 20 + 20 = 40 ∧
    8 * 5 = 40 := by
  decide

/-!
*Exercise 7.3.* A little octopus wears one ring on each of its eight arms. Four octopuses come to the party dressed this way. Is that the same number of rings as eight dancers wearing four rings each?

*Hint.* Try doubling from eight for the octopuses and from four for the dancers.

*Solution 7.3.* Double eight to sixteen and double again to 32. For the dancers, start at four and double to eight, sixteen and 32. Both groups wear 32 rings.

*Lean.* partyRings.
-/

theorem partyRings :
    4 + 4 = 8 ∧ 8 + 8 = 16 ∧
    16 + 16 = 32 ∧ 4 * 8 = 32 ∧
    8 * 4 = 32 := by
  decide

/-!
*Exercise 7.4.* A mystery strip goes into the copy machine. After the second press there are 28 stars altogether. How many stars were on the first strip? How many will there be after the third press?

*Hint.* Draw four empty strips. Try putting the same number of stars on each. Count in pairs of strips.

*Solution 7.4.* Try six stars on each strip. Doubling twice gives twelve and then 24. Too few! Try seven. You get fourteen and then 28. Seven stars on the first strip work. Any bigger group would give more than 28.

Press once more to double 28. Two twenties and two eights make forty and sixteen. That gives 56 stars on eight strips.

*Lean.* starTrials, mysteryStrip.
-/

theorem starTrials :
    2 * 6 = 12 ∧ 4 * 6 = 24 ∧
    2 * 7 = 14 ∧ 4 * 7 = 28 ∧
    40 + 16 = 56 ∧ 28 + 28 = 56 := by
  decide

theorem mysteryStrip (stars : Nat) :
    (4 * stars = 28 ↔ stars = 7) ∧
    (7 < stars → 28 < 4 * stars) ∧
    8 * 7 = 56 := by
  omega

/-!
# 8. A little less or a little more

## One row short of ten

At the fruit shop, Kai has a tray with ten rows of round spaces. Each row holds seven plums. He has a strip of card just wide enough to cover one row. You can play along by drawing a tray of dots and laying a ruler over the last row.

Look at the top of the tray. What does one whole row look like? Keep that row in mind. You will need it when deciding how much to take away.

Play a little guessing game. Let a friend look at the full tray and then turn away. Cover the last row. Ask your friend to turn back and tell you how many plums are under the card. What clues can your friend see?

*Example 8.1.* The tray is full. Kai covers the last row. How many plums can he still see?

*Proof.* Ten rows of seven hold seventy plums. He covers one row, so he hides seven plums. Start at seventy and go back seven to 63.

$$`10\times7=70\qquad 70-7=63`

There are nine rows in sight. That gives $`9\times7=63`. Lift the card to check. The seven hidden plums bring the count back to seventy.

*Lean.* plumTray, liftCard.
-/

theorem plumTray :
    10 * 7 = 70 ∧ 70 - 7 = 63 ∧
    9 * 7 = 63 := by
  decide

theorem liftCard :
    10 - 1 = 9 ∧ 63 + 7 = 70 := by
  decide

/-!
*Theorem 8.2.* To find nine groups of any size, count ten groups of that size and take away one whole group.

*Proof.* Put nine groups on a table. Set one more group beside them. You now have ten groups, and the last group is just as big as each of the others. Take that last group back. Only the nine groups you wanted remain. There is always enough to take away because that group was part of the ten.

*Lean.* tenHasOne, oneLessGroup.
-/

theorem tenHasOne (size : Nat) :
    10 * size = 9 * size + size ∧
    size ≤ 10 * size := by
  omega

theorem oneLessGroup (size : Nat) :
    9 * size = 10 * size - size := by
  omega

/-!
## Start with five for seven

*Example 8.3.* Kai needs seven baskets of eight pears each. He has room for five baskets on the counter. He puts the other two on a bench. How many pears are there?

*Proof.* The five baskets on the counter hold $`5\times8=40` pears. The two on the bench hold $`2\times8=16`. Count on from forty. Add ten to reach fifty. Add the last six to reach 56. So $`7\times8=56`.

*Lean.* pearBaskets.
-/

theorem pearBaskets :
    5 * 8 = 40 ∧ 2 * 8 = 16 ∧
    40 + 10 = 50 ∧ 50 + 6 = 56 ∧
    40 + 16 = 56 ∧ 7 * 8 = 56 := by
  decide

/-!
*Theorem 8.4.* Seven groups can be counted as five groups plus two groups. If you count nine groups of the same size instead, you have two extra groups.

*Proof.* Put down a card for each group. With seven cards, push five to the left. Two stay on the right. Count the things on each side and add the counts. To make nine cards, bring two more. They each carry a whole group. You can see the extra amount by covering the first seven cards.

*Lean.* fiveAndTwo, extraPair.
-/

theorem fiveAndTwo (size : Nat) :
    7 * size = 5 * size + 2 * size := by
  omega

theorem extraPair (size : Nat) :
    9 * size = 7 * size + 2 * size ∧
    9 * size - 7 * size = 2 * size := by
  omega

/-!
*Figure 8. One row under cover.*

Point to a row like the one under the card. How many plums did Kai hide?

## Exercises

*Exercise 8.1.* Find nine boxes of six eggs by starting with ten boxes. A friend says to take one egg away. What should you take away?

*Hint.* Touch the whole box you do not need.

*Solution 8.1.* Ten boxes hold sixty eggs. Taking away one egg leaves 59. Take away six eggs, the whole last box. That leaves $`60-6=54` eggs in nine boxes.

*Lean.* eggBox.
-/

theorem eggBox :
    10 * 6 = 60 ∧ 60 - 1 = 59 ∧
    60 - 6 = 54 ∧ 9 * 6 = 54 := by
  decide

/-!
*Exercise 8.2.* Seven cats each leave four paw prints in wet sand. Use two easy facts to count all the prints.

*Hint.* Let five cats go first. Then send the last two.

*Solution 8.2.* Five cats leave $`5\times4=20` prints. The next two leave $`2\times4=8` prints. Together they leave $`20+8=28` prints.

*Lean.* sandyPaws.
-/

theorem sandyPaws :
    5 * 4 = 20 ∧ 2 * 4 = 8 ∧
    20 + 8 = 28 ∧ 7 * 4 = 28 := by
  decide

/-!
*Exercise 8.3.* Nine packets each hold nine seeds. Can you count them by taking away a packet and then check by adding a packet to eight packets?

*Hint.* For your first count pretend you have ten packets. For the check, double nine three times.

*Solution 8.3.* Ten packets give ninety seeds. Take away nine to get 81. For eight packets double from nine to eighteen, then 36, then 72. Add one packet of nine. You get $`72+9=81` again.

*Lean.* seedPackets.
-/

theorem seedPackets :
    10 * 9 = 90 ∧ 90 - 9 = 81 ∧
    2 * 9 = 18 ∧ 4 * 9 = 36 ∧
    8 * 9 = 72 ∧ 72 + 9 = 81 ∧
    9 * 9 = 81 := by
  decide

/-!
*Exercise 8.4.* A red kite has nine ribbons. A blue kite has seven. Every ribbon on both kites holds the same number of bows. The red kite has twelve more bows than the blue one. How many bows are on each ribbon? Find both totals.

*Hint.* Match seven red ribbons with seven blue ones. Which ribbons hold the twelve extra bows?

*Solution 8.4.* Two red ribbons have no partners. They share the twelve extra bows equally. Six and six make twelve, so each ribbon has six bows.

For red, start at sixty and take away six to get 54. For blue, five ribbons give thirty bows and two give twelve. That makes 42. Check the clue. The gap is $`54-42=12`.

*Lean.* ribbonClue, kiteTotals.
-/

theorem ribbonClue (bows : Nat)
    (gap : 9 * bows = 7 * bows + 12) :
    2 * bows = 12 ∧ bows = 6 := by
  omega

theorem kiteTotals :
    6 + 6 = 12 ∧ 9 * 6 = 54 ∧
    5 * 6 = 30 ∧ 2 * 6 = 12 ∧
    30 + 12 = 42 ∧ 7 * 6 = 42 ∧
    54 - 42 = 12 := by
  decide

/-!
# 9. Detective work in a times table

## Where two fingers meet

A product is the answer to a multiplication question. A times table keeps products in little boxes. Look down the left edge for the number of groups. Look across the top for the size of each group.

Use two fingers. Slide one finger along a row from the left. Slide the other down a column from the top. The box where they meet holds the product. Try it slowly so you can tell which numbers are labels and which are answers.

You can play this game backwards too. Let a friend point to a box. Take one finger up to the top and the other across to the left. Say the two labels in the order that tells the story of the groups.

*Example 9.1.* Find row five and column seven. What belongs in the box? What belongs in the next box to the right?

*Proof.* Row five asks for five groups. Column seven asks for seven in each group. Five sevens make 35. In the next column each group has eight. Giving one more to each of the five groups adds five. So the next product is $`35+5=40`.

*Lean.* twoBoxes.
-/

theorem twoBoxes :
    5 * 7 = 35 ∧ 5 * 8 = 40 ∧
    35 + 5 = 40 := by
  decide

/-!
## Read the neighbors

*Example 9.2.* A splash of paint hides the answer in row six, column seven. The box just above it says 35. The one just to its left says 36. What is hiding under the paint?

*Proof.* From above, add one row of seven. That gives $`35+7=42`. From the left, add one to each of six groups. That gives $`36+6=42`. Both paths reach the same product, $`6\times7=42`.

*Lean.* paintSpot.
-/

theorem paintSpot :
    5 * 7 = 35 ∧ 6 * 6 = 36 ∧
    35 + 7 = 42 ∧ 36 + 6 = 42 ∧
    6 * 7 = 42 := by
  decide

/-!
*Theorem 9.3.* When the labels go up by one, a step right adds the row label. A step down adds the column label.

*Proof.* Think of a row of bowls. For a step right keep all the bowls. Drop one extra bean in every bowl. You add as many beans as there are bowls. That is the row label.

For a step down leave the beans alone and bring in one more full bowl. You add the number of beans in that bowl. That is the column label.

*Lean.* stepRight, stepDown.
-/

theorem stepRight (groups size : Nat) :
    groups * (size + 1) =
      groups * size + groups := by
  exact Nat.mul_succ _ _

theorem stepDown (groups size : Nat) :
    (groups + 1) * size =
      groups * size + size := by
  exact Nat.succ_mul _ _

/-!
## Find a missing factor

*Example 9.4.* The two numbers you multiply are called factors. A card says “four groups of the same size make 28.” Which factor is missing?

*Proof.* Keep your finger on row four. Five in each group would make twenty. Step right to 24 and then to 28. Your finger is now under seven. Four groups of seven make 28. A step farther right gives 32, already too many. Each step adds four, so there is only one fit in this row.

*Lean.* rowOfFour, missingSize.
-/

theorem rowOfFour :
    4 * 5 = 20 ∧ 4 * 6 = 24 ∧
    4 * 7 = 28 ∧ 4 * 8 = 32 := by
  decide

theorem missingSize (size : Nat) :
    4 * size = 28 ↔ size = 7 := by
  omega

/-!
*Figure 9. A splash in the times table.*

Take a step down from 35. Then try a step right from 36. What goes under the paint?

## Exercises

*Exercise 9.1.* Start at 24 in row three, column eight. Move one box down and then one right. Name both products you visit.

*Hint.* First add the column label. Look again at the row label before your next move.

*Solution 9.1.* Down one adds eight. You land on $`24+8=32` in row four. Now a step right adds four, so you land on 36 in row four, column nine.

*Lean.* cornerTurn.
-/

theorem cornerTurn :
    3 * 8 = 24 ∧ 24 + 8 = 32 ∧
    4 * 8 = 32 ∧ 32 + 4 = 36 ∧
    4 * 9 = 36 := by
  decide

/-!
*Exercise 9.2.* A picnic needs 45 cups. Each tray holds five. How many full trays make exactly 45 cups?

*Hint.* Follow column five. Try starting at the bottom with ten trays.

*Solution 9.2.* Ten trays give fifty cups. Move up one box, taking away five cups. That leaves 45 in row nine. Nine trays work because $`9\times5=45`.

*Lean.* picnicTrays.
-/

theorem picnicTrays (trays : Nat) :
    10 * 5 = 50 ∧ 50 - 5 = 45 ∧
    (trays * 5 = 45 ↔ trays = 9) := by
  omega

/-!
*Exercise 9.3.* A table includes row zero. Pat says, “My product in row zero is zero. Guess my column.” Can you tell which column Pat picked?

*Hint.* Try columns two and eight.

*Solution 9.3.* Zero groups of two give zero. Zero groups of eight also give zero. The two columns are different. In fact, with no groups at all, changing the group size always leaves the product at zero. Pat needs to give another clue.

*Lean.* patsChoices, zeroRow.
-/

theorem patsChoices :
    0 * 2 = 0 ∧ 0 * 8 = 0 ∧ 2 ≠ 8 := by
  decide

theorem zeroRow (size : Nat) : 0 * size = 0 := by
  exact Nat.zero_mul _

/-!
*Exercise 9.4.* A tiny square has been cut from a times table. The four boxes still touch. The top row reads 24, 28. The row below reads 30, 35. All the labels are gone. Can you put them back?

*Hint.* The change from 24 to 28 is a clue about a row. The change from 24 to 30 tells you something else.

*Solution 9.4.* A step right from 24 adds four. So the first row label is four. In the next row the step adds five. Those row labels are four and five.

A step down from 24 adds six. A step down from 28 adds seven. The columns are six and seven. Check all four corners with $`4\times6`, $`4\times7`, $`5\times6` and $`5\times7`. They give 24, 28, 30 and 35 in order.

*Lean.* cornerClues, cornerCheck.
-/

theorem cornerClues (row col : Nat)
    (start : row * col = 24)
    (right : row * (col + 1) = 28)
    (down : (row + 1) * col = 30) :
    row = 4 ∧ col = 6 := by
  rw [stepRight, start] at right
  rw [stepDown, start] at down
  omega

theorem cornerCheck :
    4 * 6 = 24 ∧ 4 * 7 = 28 ∧
    5 * 6 = 30 ∧ 5 * 7 = 35 ∧
    35 - 30 = 5 ∧ 35 - 28 = 7 := by
  decide

/-!
# 10. A new bundle of ten

## Ten groups first

Rosa has a box of little cubes that click together. She likes to make short trains, each just the same length. Today she wants to count the cubes in a long line of short trains.

Draw a loop around the first ten trains. Leave any extra trains outside. Point to the number of trains inside the loop. Then point to the number of cubes in just one train. Which number will you say first when you read the multiplication?

*Example 10.1.* Rosa makes twelve trains of four cubes. How many cubes does she use?

*Proof.* The loop holds ten trains of four. Inside there are $`10\times4=40` cubes. The two trains outside give $`2\times4=8` more. Put forty and eight together.

$$`12\times4=40+8=48`

Rosa used 48 cubes. Check the train count too. Ten inside and two outside make twelve.

*Lean.* dozenTrains.
-/

theorem dozenTrains :
    10 + 2 = 12 ∧ 10 * 4 = 40 ∧
    2 * 4 = 8 ∧ 40 + 8 = 48 ∧
    12 * 4 = 48 := by
  decide

/-!
## Click ten cubes together

*Example 10.2.* Rosa makes fourteen trains of three blue or green cubes each. The first ten trains are blue. The last four are green. Find the total. How many long sticks of ten cubes can she build with these cubes? How many loose cubes will be left?

*Proof.* The blue trains use $`10\times3=30` cubes. Break them up and click the cubes into three sticks of ten. Try lining up the ten short trains, one below another. Take the first cube from each train for the first stick. Then take the middle cubes. Save the end cubes for the last stick.

The green trains use $`4\times3=12` cubes. That is enough for a whole new stick of ten with two cubes left over.

$$`30+12=30+10+2=42`

Count the sticks. Three blue sticks and one green stick make four sticks of ten. With two loose cubes that makes 42. We call making a new ten this way regrouping. Look where the new ten came from. It was hiding in the twelve green cubes!

*Lean.* shortTrains, longSticks.
-/

theorem shortTrains :
    10 * 3 = 30 ∧ 4 * 3 = 12 ∧
    12 = 10 + 2 ∧ 30 + 12 = 42 ∧
    14 * 3 = 42 := by
  decide

theorem longSticks :
    3 * 10 = 30 ∧ 3 + 1 = 4 ∧
    30 + 10 + 2 = 42 ∧ 4 * 10 + 2 = 42 := by
  decide

/-!
## More than one loop

*Theorem 10.3.* To multiply a two-digit number of groups by the size of each group, make loops of ten groups. Count the things in all the loops. Add the things in the extra groups. You can trade ten loose things for one bundle of ten without changing the total.

*Proof.* Each loop has ten groups of the same size. Once you count one loop, use that count for each loop. Every group belongs to one loop or sits outside. Adding the two counts includes every object once. If you tie ten loose things together, those same ten things are still there inside the bundle.

*Lean.* bundleTrade, tensFirst.
-/

theorem bundleTrade (sticks loose : Nat) :
    sticks * 10 + (10 + loose) =
      (sticks + 1) * 10 + loose := by
  omega

theorem tensFirst (tens ones size : Nat) :
    (tens * 10 + ones) * size =
      tens * (10 * size) + ones * size := by
  rw [Nat.add_mul, Nat.mul_assoc]

/-!
*Example 10.4.* Count 24 packs of four crayons.

*Proof.* Draw two loops of ten packs. Leave four packs outside. Each loop holds forty crayons. Two loops hold eighty. The extra packs hold sixteen. Add a ten and then six. The count goes from eighty to ninety to 96 crayons.

*Lean.* crayonPacks.
-/

theorem crayonPacks :
    2 * 10 + 4 = 24 ∧ 2 * (10 * 4) = 80 ∧
    4 * 4 = 16 ∧ 80 + 10 = 90 ∧
    90 + 6 = 96 ∧ 24 * 4 = 96 := by
  decide

/-!
*Figure 10. Short trains and long sticks.*

Trace the blue cubes first. Find the new green stick of ten. Where did the two loose cubes come from?

## Exercises

*Exercise 10.1.* Thirteen birds each leave two footprints. Draw a loop around ten birds. Count all the prints.

*Hint.* Count the prints outside the loop separately.

*Solution 10.1.* Ten birds make twenty prints. Three more birds make six prints. That gives $`20+6=26` prints altogether.

*Lean.* birdTracks.
-/

theorem birdTracks :
    10 * 2 = 20 ∧ 3 * 2 = 6 ∧
    20 + 6 = 26 ∧ 13 * 2 = 26 := by
  decide

/-!
*Exercise 10.2.* Sam counts seventeen bags of five nuts. He says, “Fifty for the ten bags, plus seven. That makes 57.” Help Sam fix his count.

*Hint.* Seven what? Bags or nuts?

*Solution 10.2.* Sam counted just one nut for each extra bag. Seven bags of five hold 35 nuts. Add thirty to fifty and then add five. There are 85 nuts.

*Lean.* countBags.
-/

theorem countBags :
    10 * 5 = 50 ∧ 50 + 7 = 57 ∧
    7 * 5 = 35 ∧ 50 + 30 + 5 = 85 ∧
    17 * 5 = 85 := by
  decide

/-!
*Exercise 10.3.* Can 25 tables with four seats each hold exactly 100 guests?

*Hint.* Try two loops and five extra tables.

*Solution 10.3.* Twenty tables have eighty seats. Five more tables have twenty seats. Yes! Eighty and twenty make exactly 100.

*Lean.* dinnerSeats.
-/

theorem dinnerSeats :
    20 * 4 = 80 ∧ 5 * 4 = 20 ∧
    80 + 20 = 100 ∧ 25 * 4 = 100 := by
  decide

/-!
*Exercise 10.4.* Rosa wrote this note yesterday. “I made 92 cubes into short trains. Each train has four cubes. After I put ten trains in each of two loops, some trains were still outside.” How many trains were outside? How many did Rosa make altogether? Could another answer fit?

*Hint.* Find how many cubes the two loops use. Build the extra trains with what is left.

*Solution 10.4.* Two loops use eighty cubes. Take eighty from 92. Twelve cubes are left. Make trains of four. Count four, eight, twelve. That makes three extra trains. All the cubes are used up, so there is no room for a fourth. Two trains would leave cubes unused.

Add three trains to twenty to get 23. Check by putting the two counts back together. Eighty and twelve make 92.

*Lean.* outsideCount, onlyTrainCount.
-/

theorem outsideCount :
    92 - 80 = 12 ∧ 2 * 4 = 8 ∧
    3 * 4 = 12 ∧ 12 < 4 * 4 ∧
    80 + 12 = 92 ∧ 23 * 4 = 92 := by
  decide

theorem onlyTrainCount (extra : Nat) :
    (20 + extra) * 4 = 92 ↔
      extra = 3 ∧ 20 + extra = 23 := by
  omega

end S3.Products

/-!
# 11. One for each plate
-/

namespace S3.Shares

/-!
Set out three paper plates. Find some buttons to be pretend muffins. You are running the snack table for three teams. Each team gets one plate, and every team should get the same number of muffins.

Try giving a muffin to the first team, then one to the next team, then one to the last team. That is one round. Where will you put the next muffin? How will you know when you have made three equal shares?

## Take turns around the table

*Example 11.1.* Share $`15` muffins equally among three plates. Each plate gets five muffins.

*Proof.* Give one muffin to each plate. You have used three. Go around again. Now you have used six. Keep going, and say how many muffins have gone onto the plates altogether at the end of each round.

$$`3,\quad 6,\quad 9,\quad 12,\quad 15`

You made five rounds. Each plate got one muffin on each trip around the table. That is five muffins on each plate. Three plates of five use all fifteen.

*Lean.* muffinRounds.
-/

theorem muffinRounds :
    [3*1,3*2,3*3,3*4,3*5] = [3,6,9,12,15] ∧
    3 * 5 = 15 ∧ 15 / 3 = 5 := by
  decide +kernel

/-!
Here is a new sign, $`\div`. Read it as “divided by.” Sharing equally is one way to think about division. Write the whole amount first, then the division sign, then the number of plates. For the snack table, read $`15\div3=5` as “fifteen divided by three equals five.”

*Theorem 11.2.* Each new round adds one to every plate. To find how many more muffins you need for that round, count the plates.

*Proof.* Leave the old muffins where they are. Line up one new muffin beside each plate. Now slide each new muffin onto its plate. Every plate has one more than before. The line of new muffins had exactly as many muffins as there were plates.

*Lean.* nextRound.
-/

theorem nextRound (plates each : Nat) :
    plates * (each + 1) =
      plates * each + plates := by
  exact Nat.mul_succ _ _

/-!
## Check a share

*Example 11.3.* A baker has $`24` rolls for four baskets. He tries five rolls in each basket. He needs one more round.

*Proof.* Four baskets of five hold $`20` rolls. The baker has $`24-20=4` left. That is one more for each basket. He finishes with six in each. Check the answer by counting four groups of six.

$$`24\div4=6\qquad 4\times6=24`

*Lean.* rollBaskets.
-/

theorem rollBaskets :
    4 * 5 = 20 ∧ 24 - 20 = 4 ∧
    5 + 1 = 6 ∧ 24 / 4 = 6 ∧ 4 * 6 = 24 := by
  decide +kernel

/-!
*Theorem 11.4.* To check an equal share with nothing left over, multiply the number of plates by the number on each plate. You need at least one plate. If the product is the starting amount, the share is right.

*Proof.* The plates are equal groups. Multiplication counts everything in those groups. If this count matches what you started with, you have used everything. A bigger share on every plate would need more muffins. A smaller share would leave some out. Only one share can pass this check.

*Lean.* checkShare.
-/

theorem checkShare (n p s : Nat) (h : 0 < p)
    (all : n = p*s) :
    n / p = s ∧ ∀ k, n = p*k → k = s := by
  refine ⟨Nat.div_eq_of_eq_mul_right h all,?_⟩
  intro k same
  exact Nat.eq_of_mul_eq_mul_left h
    (same.symm.trans all)

/-!
*Figure 11. A round of muffins.*

Find a muffin in a red wrapper on each plate. Try the other colors one at a time. How many rounds can you count?

## Exercises

*Exercise 11.1.* Deal $`18` cards equally to three players. How many cards does each player get? Write a division fact and check it.

*Hint.* Say the threes as you deal. Keep track of your rounds on your fingers.

*Solution 11.1.* The counts are $`3,6,9,12,15,18`. You made six rounds. Each player gets six cards. Write $`18\div3=6`. Check with $`3\times6=18`.

*Lean.* cardDeal.
-/

theorem cardDeal :
    [3*1,3*2,3*3,3*4,3*5,3*6] =
      [3,6,9,12,15,18] ∧
    18 / 3 = 6 ∧ 3 * 6 = 18 := by
  decide +kernel

/-!
*Exercise 11.2.* Lee puts seven buttons on one plate, five on another and six on the last. Make the shares equal by moving just one button.

*Hint.* Which plate has the most? Which has the fewest?

*Solution 11.2.* Move one button from the plate with seven to the plate with five. Now both have six. The third already has six. The three plates still hold all $`18` buttons.

*Lean.* buttonSwap.
-/

theorem buttonSwap :
    7 - 1 = 6 ∧ 5 + 1 = 6 ∧
    7 + 5 + 6 = 18 ∧ 3 * 6 = 18 := by
  decide +kernel

/-!
*Exercise 11.3.* Share $`20` beads among five children. Then try sharing the same beads among four children. Which group gets more beads per child?

*Hint.* Write a multiplication check for each group of children.

*Solution 11.3.* Five children get four each because $`5\times4=20`. Four children get five each because $`4\times5=20`. Each child in the smaller group gets one more bead.

*Lean.* beadShares.
-/

theorem beadShares :
    20 / 5 = 4 ∧ 5 * 4 = 20 ∧
    20 / 4 = 5 ∧ 4 * 5 = 20 ∧ 5 - 4 = 1 := by
  decide +kernel

/-!
*Exercise 11.4.* Four covered plates hold equal shares of cookies. A helper slips two more cookies onto each plate. Now there are $`36` cookies in all. How many were under each cover at the start? Find two ways to tell.

*Hint.* Try lifting one cover first. Then try counting all the extra cookies first.

*Solution 11.4.* Each plate now holds $`36\div4=9`. Take away the two new cookies on that plate. Seven were there before.

For another way, count four pairs of new cookies. That is eight. The plates started with $`36-8=28` cookies. Sharing $`28` among four plates gives seven on each. Both ways agree.

*Lean.* coveredPlates.
-/

theorem coveredPlates :
    36 / 4 = 9 ∧ 9 - 2 = 7 ∧
    4 * 2 = 8 ∧ 36 - 8 = 28 ∧ 28 / 4 = 7 ∧
    ∀ s : Nat, 4 * (s+2) = 36 → s = 7 := by
  refine ⟨rfl,rfl,rfl,rfl,rfl,?_⟩
  intro s h
  omega

/-!
# 12. How many bundles?

A parade is coming. You are at the flag table. Your job is to tie a ribbon around every four flags. You have a pile of flags and a roll of ribbon.

Think about the question before you start. Do you know how many bundles you will make? Do you know how many flags belong in one bundle? Put four fingers on the desk to remind yourself which number the parade leader gave you.

## Tie a ribbon for each group

*Example 12.1.* With $`20` flags you can make five bundles of four. You need five ribbons.

*Proof.* Count out four flags and tie the first ribbon. There are sixteen flags still in the pile. Count out four more for each ribbon. Read the pile counts from left to right.

$$`20,\quad16,\quad12,\quad8,\quad4,\quad0`

Each move to the next number means you took four flags. Count the moves, starting with the move from twenty to sixteen. Five moves take you to zero. You made five bundles. Check with $`5\times4=20`. Write $`20\div4=5`.

*Lean.* paradeFlags.
-/

theorem paradeFlags :
    [20-4,16-4,12-4,8-4,4-4] =
      [16,12,8,4,0] ∧
    5 * 4 = 20 ∧ 20 / 4 = 5 := by
  decide +kernel

/-!
Taking away the same amount over and over is called repeated subtraction. Try it on a number line. Start at the number of flags in the pile. Make a jump back each time you tie a ribbon. Use a little mark above each jump to help you count.

*Example 12.2.* A pile of $`12` flags makes three bundles of four. There are four numbers on the list of pile counts, but only three jumps.

*Proof.* Start at twelve. Jump to eight, then four, then zero. At twelve you had made no bundle yet. Mark the jumps as you say “one, two, three.” Check by putting the three bundles together. Four plus four plus four makes twelve.

*Lean.* countJumps.
-/

theorem countJumps :
    [12,12-4,8-4,4-4] = [12,8,4,0] ∧
    [12,8,4,0].length = 4 ∧
    4+4+4 = 12 ∧ 12 / 4 = 3 := by
  decide +kernel

/-!
## Find the missing count

*Theorem 12.3.* Suppose the pile makes whole bundles with nothing left. Each bundle has at least one flag. Dividing the starting count by the bundle size tells you how many bundles you made.

*Proof.* Imagine untying every ribbon. Put one bundle back in the pile at a time. Each bundle adds the same number of flags. The number of bundles times the size of a bundle gives the starting count.

Run the story backward. Each subtraction removes one bundle. Once you have taken them all out, the pile is empty. The count of subtractions is the missing number of groups in the multiplication.

*Lean.* unpackAll, bundleCount.
-/

def takeBundles : Nat → Nat → Nat → Nat
  | 0, _, pile => pile
  | n+1, size, pile =>
    takeBundles n size (pile-size)

theorem unpackAll (n size : Nat) :
    takeBundles n size (n * size) = 0 := by
  induction n with
  | zero => simp [takeBundles]
  | succ n ih =>
    rw [takeBundles, Nat.succ_mul,
        Nat.add_sub_cancel, ih]

theorem bundleCount (total groups size : Nat)
    (h : 0 < size) (e : total = groups*size) :
    total / size = groups ∧
    takeBundles groups size total = 0 := by
  subst total
  exact ⟨Nat.mul_div_cancel groups h,unpackAll _ _⟩

/-!
*Example 12.4.* Two stories can use $`30\div5=6`. Listen for what the six counts.

*Proof.* Share thirty flags among five teams. Five teams with six flags each use thirty flags. Here six counts flags for one team.

Now put thirty flags into bundles of five. Six bundles of five use thirty flags. Here six counts bundles. Both stories fit the division fact. The words after the answer tell us which story we mean.

*Lean.* twoFlagStories.
-/

theorem twoFlagStories :
    5 * 6 = 30 ∧ 6 * 5 = 30 ∧
    30 / 5 = 6 := by
  decide +kernel

/-!
*Figure 12. Ribbons for the parade.*

Start at 20 and trace the jumps back to zero. Point to the ribbon that goes with each jump.

## Exercises

*Exercise 12.1.* A drummer makes $`18` taps, resting after every three taps. Count the rest after the last tap too. How many rests are there?

*Hint.* Cross off three taps for every rest.

*Solution 12.1.* The numbers of taps still to play are $`15,12,9,6,3,0`. Count six rests. Six groups of three taps make eighteen taps.

*Lean.* drumBreaks.
-/

theorem drumBreaks :
    [18-3,15-3,12-3,9-3,6-3,3-3] =
      [15,12,9,6,3,0] ∧
    18 / 3 = 6 ∧ 6 * 3 = 18 := by
  decide +kernel

/-!
*Exercise 12.2.* A dancer counts back $`24,18,12,6,0`. How big is each jump? Write the division fact.

*Hint.* Compare the first two numbers. Check the other jumps too.

*Solution 12.2.* Each number is six less than the last. There are four jumps, so $`24\div6=4`. The starting number tells where to stand before jumping.

*Lean.* danceJumps.
-/

theorem danceJumps :
    [24-18,18-12,12-6,6-0] = [6,6,6,6] ∧
    24 / 6 = 4 := by
  decide +kernel

/-!
*Exercise 12.3.* There are $`32` children. Each row of marchers needs eight children. Is the answer four children or four rows?

*Hint.* Say what you count each time you take eight from the waiting line.

*Solution 12.3.* Every eight children make one row. Four rows use $`4\times8=32` children. The answer is four rows. Each row still has eight children.

*Lean.* marchers.
-/

theorem marchers :
    4 * 8 = 32 ∧ 32 / 8 = 4 := by
  decide +kernel

/-!
*Exercise 12.4.* The last $`28` flags are in bundles of four. The leader needs two bundles of six instead, with the rest still in fours. How many ribbons will you save?

*Hint.* How many old bundles should you untie to get twelve flags?

*Solution 12.4.* You started with seven ribbons. Untie three bundles of four. Their twelve flags make two bundles of six. Four old bundles stay tied. Count four old ribbons and two new ones. Six ribbons do the job, so you save one.

*Lean.* spareRibbon.
-/

theorem spareRibbon :
    28 / 4 = 7 ∧ 3 * 4 = 12 ∧ 2 * 6 = 12 ∧
    7 - 3 = 4 ∧ 4 * 4 + 2 * 6 = 28 ∧
    4 + 2 = 6 ∧ 7 - 6 = 1 := by
  decide +kernel

/-!
# 13. A family of facts

Cut a rectangle out of paper. Draw four rows of little apples, six in each row. You can use dots for the apples. Put a finger on the first apple in each row. Now give your paper a quarter turn. Where did your fingers land?

We are going to tell several stories about one picture. For each story listen for the whole amount, the number of groups and the size of each group.

## Turn the apple tray

*Example 13.1.* The numbers $`4`, $`6` and $`24` make a family of four facts.

*Proof.* Count the apples by rows. Four rows with six in each row give $`4\times6=24`. Turn the tray. You see six rows with four in each. The same apples give $`6\times4=24`.

Imagine sharing all the apples along the four rows of the first picture. Each row gets six. In the turned picture, share along six rows. Each row gets four. Here is the family together.

$$`\begin{aligned} 4\times6&=24 &6\times4&=24\\ 24\div4&=6 &24\div6&=4 \end{aligned}`

*Lean.* apples.
-/

theorem apples :
    4 * 6 = 24 ∧ 6 * 4 = 24 ∧
    24 / 4 = 6 ∧ 24 / 6 = 4 := by
  decide +kernel

/-!
*Theorem 13.2.* Start with a multiplication of two numbers bigger than zero. You can switch the numbers to make a multiplication fact. You can also divide the total by either number to get the other.

*Proof.* Make a rectangle with the first number telling the number of rows. Use the second number to tell how many dots go in each row. Turn the rectangle. The old columns become rows, and every dot is still there. So both orders give the same total.

Use each picture as a sharing check. The total divided by the number of rows gives the size of one row. The two pictures give the two division facts.

*Lean.* factFamily.
-/

theorem factFamily (rows size : Nat)
    (a : 0 < rows) (b : 0 < size) :
    rows * size = size * rows ∧
    rows * size / rows = size ∧
    rows * size / size = rows :=
  ⟨Nat.mul_comm _ _,Nat.mul_div_cancel_left _ a,
    Nat.mul_div_cancel _ b⟩

/-!
## Where can zero go?

The number after the division sign is called the divisor. When we work with whole numbers, we use a divisor bigger than zero. Let's find out why.

*Example 13.3.* It is fine to share zero apples among five baskets. Each gets zero.

*Proof.* Start with five empty baskets. You have no apples to put in any of them. Every basket holds the same amount, zero. Five groups of zero give zero. The check works, so $`0\div5=0`.

*Lean.* emptyBaskets, zeroShared.
-/

theorem emptyBaskets :
    5 * 0 = 0 ∧ 0 / 5 = 0 := by
  decide +kernel

theorem zeroShared (b : Nat) (h : 0 < b) :
    0 / b = 0 :=
  Nat.div_eq_of_lt h

/-!
*Theorem 13.4.* Dividing by zero cannot give a single answer by our multiplication check.

*Proof.* Try to share five apples among zero baskets. There is nowhere to put even one apple. Zero groups of any size give zero. No size will give five, or any other total bigger than zero.

Now start with no apples and no baskets. Try zero groups of two. Try zero groups of nine. Both products are zero. The check cannot pick just one answer. That is why we leave division by zero out of our fact families.

*Lean.* noBaskets, manyChecks.
-/

theorem noBaskets (total : Nat) (h : 0 < total) :
    ∀ size : Nat, 0 * size ≠ total := by
  intro size
  rw [Nat.zero_mul]
  omega

theorem manyChecks :
    (∀ size : Nat, 0 * size = 0) ∧
    0 * 2 = 0 ∧ 0 * 9 = 0 ∧ 2 ≠ 9 := by
  exact ⟨Nat.zero_mul,rfl,rfl,by decide⟩

/-!
*Figure 13. Turn the apple tray.*

Count across the first row on each tray. What happened to the four rows when the tray turned?

## Exercises

*Exercise 13.1.* You know $`7\times3=21`. Give the turned fact and the two division facts.

*Hint.* Start both divisions with the total.

*Solution 13.1.* Turn seven rows of three into three rows of seven. That gives $`3\times7=21`. Share among seven rows to get $`21\div7=3`. Share among three rows to get $`21\div3=7`.

*Lean.* turnedRows.
-/

theorem turnedRows :
    7 * 3 = 21 ∧ 3 * 7 = 21 ∧
    21 / 7 = 3 ∧ 21 / 3 = 7 := by
  decide +kernel

/-!
*Exercise 13.2.* Try making a family for $`5\times5`. How many different facts can you write?

*Hint.* Look at the shape of the dots before and after you turn the paper.

*Solution 13.2.* A square with five rows of five still has five rows of five after a turn. Both multiplication stories say $`5\times5=25`. Both sharing stories say $`25\div5=5`. There are only two different facts.

*Lean.* squareFacts.
-/

theorem squareFacts :
    5 * 5 = 25 ∧ 25 / 5 = 5 ∧
    [(5,5),(5,5)].eraseDups.length +
      [(25,5),(25,5)].eraseDups.length = 2 := by
  decide +kernel

/-!
*Exercise 13.3.* Pat writes $`0\div8=0` and $`8\div0=0`. Which sentence can go on the wall?

*Hint.* Multiply the number after the division sign by Pat's answer.

*Solution 13.3.* The first sentence works because $`8\times0=0`. In the second, zero groups of zero give zero, not eight. No size of group will work there. Keep just the first sentence.

*Lean.* wallCheck.
-/

theorem wallCheck :
    0 / 8 = 0 ∧ 8 * 0 = 0 ∧ 0 * 0 = 0 ∧
    ∀ n : Nat, 0 * n ≠ 8 := by
  exact ⟨rfl,rfl,rfl,noBaskets 8 (by decide)⟩

/-!
*Exercise 13.4.* A tray holds $`36` apples. Its short side has four apples. A second tray holds the same number in a square with six apples on a side. A box covers the long side of the first tray. How many apples does it hide along that side? Which tray gives more different facts?

*Hint.* Find the missing side by sharing into four rows. Check for facts that repeat.

*Solution 13.4.* Four rows of nine make $`36`, so the hidden side has nine apples. The first tray gives $`4\times9` and $`9\times4`, both equal to $`36`. Its divisions are $`36\div4=9` and $`36\div9=4`. The square gives only $`6\times6=36` and $`36\div6=6`. The first tray gives four different facts, two more than the square.

*Lean.* trayContest.
-/

theorem trayContest :
    4 * 9 = 36 ∧ 9 * 4 = 36 ∧
    36 / 4 = 9 ∧ 36 / 9 = 4 ∧
    6 * 6 = 36 ∧ 36 / 6 = 6 ∧
    [(4,9),(9,4),(36,4),(36,9)].eraseDups.length =
      4 ∧ [(6,6),(6,6)].eraseDups.length +
      [(36,6),(36,6)].eraseDups.length = 2 ∧
    4 - 2 = 2 := by
  decide +kernel

/-!
# 14. What stays on the sand?

Mina collects shells on a beach walk. She wants to put them into little bags with five shells in every bag. Try being Mina. Use buttons for shells and draw circles for the bags.

You can close a bag as soon as it holds five. Keep the other shells on a patch of sand. What should you write in your notebook if the last few shells do not fill a bag?

## Two numbers to report

*Example 14.1.* Mina has $`17` shells. She fills three bags and has two shells left on the sand.

*Proof.* Fill one bag of five. You have twelve shells left. Fill a second bag. Seven are left. Fill a third bag. Two are left. Two is less than five, so stop.

Three full bags hold $`15` shells. Add the two on the sand to get all $`17` back.

$$`3\times5+2=17`

*Lean.* beachBags.
-/

theorem beachBags :
    17 - 5 = 12 ∧ 12 - 5 = 7 ∧ 7 - 5 = 2 ∧
    2 < 5 ∧ 3 * 5 + 2 = 17 ∧
    17 / 5 = 3 ∧ 17 % 5 = 2 := by
  decide +kernel

/-!
We say “seventeen divided by five is three with a remainder of two.” The number of full groups is called the quotient. The number left over is called the remainder. Some people write the answer as $`3` remainder $`2`.

*Example 14.2.* Mina's friend writes “two bags and seven left.” All the shells are there, but the packing is unfinished.

*Proof.* Two bags and seven loose shells make $`2\times5+7=17`. Look at those seven. Five can go into a new bag. That makes three full bags with two left. A correct count of the shells is just the first check. Also check that you cannot fill another bag.

*Lean.* unfinishedBags.
-/

theorem unfinishedBags :
    2 * 5 + 7 = 17 ∧ 5 ≤ 7 ∧
    7 - 5 = 2 ∧ 2 + 1 = 3 ∧
    2 * 5 + 7 = 3 * 5 + 2 := by
  decide +kernel

/-!
## How do we know we are done?

*Theorem 14.3.* With a group size bigger than zero, keep making full groups while you can. At the end, the remainder is smaller than the group size. The full groups and the remainder together give the starting amount.

*Proof.* Each time you make a group, you move at least one item out of the loose pile. The pile cannot keep getting smaller forever. If you still have enough for a group, you have another move. When you stop, the loose pile must be smaller than a group.

Every item is either in a full group or still loose. Count the groups by multiplication, then add the loose items. You have counted every item once.

*Lean.* oneLessPile, finishPacking.
-/

theorem oneLessPile (pile size : Nat)
    (a : 0 < size) (b : size ≤ pile) :
    pile-size < pile ∧ pile-size+size = pile := by
  omega

theorem finishPacking (n d : Nat) (h : 0 < d) :
    n % d < d ∧ n / d * d + n % d = n := by
  refine ⟨Nat.mod_lt n h,?_⟩
  rw [Nat.mul_comm, Nat.div_add_mod]

/-!
*Theorem 14.4.* For the same total and the same group size, only one pair of answers can pass both checks.

*Proof.* Line up the bags in two finished packings. Match each bag in one row with a bag in the other row. Suppose one row has an extra bag. The shorter row would need at least a whole bag of loose shells to catch up. Its remainder is too small for that.

So the rows must have the same number of bags. Both rows used the same number of shells. That leaves the same number loose too.

*Lean.* fullCount, uniquePacking.
-/

theorem fullCount (n d q r : Nat)
    (sum : q*d+r = n) (small : r < d) :
    n / d = q := by
  apply Nat.div_eq_of_lt_le
  · omega
  · rw [Nat.succ_mul]
    omega

theorem uniquePacking (n d q r k s : Nat)
    (a : q*d+r = n) (b : r < d)
    (c : k*d+s = n) (e : s < d) :
    q = k ∧ r = s := by
  have t := (fullCount n d q r a b).symm.trans
    (fullCount n d k s c e)
  subst k
  exact ⟨rfl,by omega⟩

/-!
*Figure 14. Shells on the sand.*

Count the shells in each bag. Where can you see the remainder? Could you fill another bag?

## Exercises

*Exercise 14.1.* Put $`26` shells into bags of six. Give the quotient and the remainder. Check both.

*Hint.* Find the largest count by sixes that fits.

*Solution 14.1.* Four bags hold $`24` shells. Two stay loose. The quotient is four and the remainder is two. Check $`4\times6+2=26` and $`2<6`. Five bags would need $`30` shells.

*Lean.* sixShells.
-/

theorem sixShells :
    26 / 6 = 4 ∧ 26 % 6 = 2 ∧
    4 * 6 + 2 = 26 ∧ 2 < 6 ∧ 5 * 6 = 30 := by
  decide +kernel

/-!
*Exercise 14.2.* Pack three shells in bags meant to hold eight each. What are your two answers? Now try sixteen shells.

*Hint.* Zero can be one of your answers.

*Solution 14.2.* Three shells fill no bag. The quotient is zero and the remainder is three. Sixteen shells fill two bags of eight exactly. This time the quotient is two and the remainder is zero.

*Lean.* twoZeros.
-/

theorem twoZeros :
    3 / 8 = 0 ∧ 3 % 8 = 3 ∧
    16 / 8 = 2 ∧ 16 % 8 = 0 := by
  decide +kernel

/-!
*Exercise 14.3.* A note says “four full bags, three left, $`31` shells.” How many shells go in one bag?

*Hint.* Set the loose shells aside before sharing.

*Solution 14.3.* The full bags hold $`31-3=28` shells. Share among four bags to get seven each. Three is less than seven, so the remainder fits.

*Lean.* missingSize.
-/

theorem missingSize :
    31 - 3 = 28 ∧ 28 / 4 = 7 ∧ 3 < 7 ∧
    ∀ d : Nat, 4*d + 3 = 31 → d = 7 := by
  refine ⟨rfl,rfl,by decide,?_⟩
  intro d e
  omega

/-!
*Exercise 14.4.* Mina has more than $`20` shells but fewer than $`30`. Bags of five leave two loose. Bags of four leave three loose. How many shells does Mina have?

*Hint.* Start with the bags of five. Which totals could work? Test those with bags of four.

*Solution 14.4.* Four fives and two make $`22`. Five fives and two make $`27`. The next five would take you past the limit. Try $`22` in fours. Five fours leave two. Try $`27`. Six fours leave three. Mina has $`27` shells.

*Lean.* secretShells.
-/

theorem secretShells :
    22 % 4 = 2 ∧ 27 % 4 = 3 ∧ 27 % 5 = 2 ∧
    ∀ n : Nat, 20 < n → n < 30 → n % 5 = 2 →
      (n = 22 ∨ n = 27) ∧ (n % 4 = 3 → n = 27) := by
  refine ⟨rfl,rfl,rfl,?_⟩
  intro n a b c
  omega

/-!
# 15. Do we need one more?

At the fair you can ride a little train, buy a bag of stickers or play a game. All three stalls have a sign with a big five on it. Take a look at what the five means at each stall.

Listen closely to the words at the end of each question. Does everyone have to ride? Must a bag be full to sell it? Are you being asked about the coins you keep?

## A seat for everyone

*Example 15.1.* The train has five seats for riders. Each child needs a seat. There are $`23` children waiting to ride once each. The train needs five trips.

*Proof.* Fill every seat on the first four trips. That takes $`4\times5=20` children. Three are still waiting. They can all ride on the fifth trip, with two seats free.

Four trips cannot take everyone. Five trips can. The answer is five trips, even though only four trips are full.

*Lean.* trainSeats.
-/

theorem trainSeats :
    4 * 5 = 20 ∧ 23 - 20 = 3 ∧
    5 - 3 = 2 ∧ 4 * 5 < 23 ∧ 23 ≤ 5 * 5 ∧
    ∀ trips : Nat, 23 ≤ trips*5 → 5 ≤ trips := by
  refine ⟨rfl,rfl,rfl,by decide,by decide,?_⟩
  intro trips h
  omega

/-!
## Full bags or loose coins?

*Example 15.2.* A seller has $`23` stickers. Each bag for sale must have five stickers. The seller can put four bags on the stall.

*Proof.* Four bags use twenty stickers. Three stickers stay on the table. That is too few to fill the fifth bag. The seller keeps the three loose stickers for later. Here the answer counts only full bags.

*Lean.* fullStickerBags.
-/

theorem fullStickerBags :
    23 / 5 = 4 ∧ 23 % 5 = 3 ∧
    4 * 5 + 3 = 23 ∧ 3 < 5 ∧
    ∀ bags : Nat, bags*5 ≤ 23 → bags ≤ 4 := by
  refine ⟨rfl,rfl,rfl,by decide,?_⟩
  intro bags h
  omega

/-!
*Example 15.3.* You have $`23` coins. A game costs five coins. You play as many times as you can. How many coins are still in your pocket? Three.

*Proof.* Pay five coins for each game. Your pocket count goes from $`23` to $`18`, then $`13`, then $`8`, then $`3`. You played four games. You cannot pay for another. This question asks what is left, so report the remainder, three coins.

*Lean.* pocketCoins.
-/

theorem pocketCoins :
    [23-5,18-5,13-5,8-5] = [18,13,8,3] ∧
    3 < 5 ∧ 23 / 5 = 4 ∧ 23 % 5 = 3 := by
  decide +kernel

/-!
## When to round up

Going up from the number of full trips to the next whole number of trips is called rounding up. Before you do it, check who is still waiting.

*Theorem 15.4.* Fill each trip until everyone has ridden. If anyone is left after the full trips, you need exactly one more trip. If nobody is left, you need no extra trip. The train must have at least one seat for riders.

*Proof.* Count the riders who fit on the full trips. If that is everyone, one fewer trip would lose a whole row of seats you need. If the line was empty to begin with, you need zero trips.

Now suppose some riders are left. There are too few for another full load. They all fit on one more trip. Without it the full trips have no space for them. So one more trip is both needed and enough.

*Lean.* justFull, roundTrips.
-/

theorem justFull (full seats trips : Nat)
    (h : 0 < seats) :
    full*seats ≤ trips*seats ↔ full ≤ trips :=
  ⟨fun e => Nat.le_of_mul_le_mul_right e h,
    fun e => Nat.mul_le_mul_right seats e⟩

theorem roundTrips (q r seats trips : Nat)
    (left : 0 < r) (small : r < seats) :
    q*seats + r ≤ trips*seats ↔ q+1 ≤ trips := by
  constructor
  · intro fit
    by_cases t : trips ≤ q
    · have u := Nat.mul_le_mul_right seats t
      omega
    · omega
  · intro h
    have e := Nat.mul_le_mul_right seats h
    rw [Nat.succ_mul] at e
    omega

/-!
*Figure 15. The last train ride.*

Follow each trip along a row of windows. On which trip do you see empty seats? How many riders are on that trip?

## Exercises

*Exercise 15.1.* There are $`34` toy cars. A box holds six. How many boxes can you fill? How many boxes do you need to put all the cars away?

*Hint.* Put the last few cars beside the full boxes. Are they put away yet?

*Solution 15.1.* Five full boxes hold $`30` cars. Four cars still need a home. You can fill five boxes, but it takes six boxes to put everything away.

*Lean.* toyGarage.
-/

theorem toyGarage :
    34 / 6 = 5 ∧ 5 * 6 = 30 ∧ 34 % 6 = 4 ∧
    ∀ b : Nat, 34 ≤ b*6 ↔ 6 ≤ b := by
  refine ⟨rfl,rfl,rfl,?_⟩
  intro b
  omega

/-!
*Exercise 15.2.* Seven children can sit at each table. For $`28` children, Jen rents five tables. Is one table spare?

*Hint.* Check the remainder before you round up.

*Solution 15.2.* Four tables seat $`4\times7=28` children. The remainder is zero. Everyone already has a seat at four tables. Jen has one spare table.

*Lean.* spareTable.
-/

theorem spareTable :
    4 * 7 = 28 ∧ 28 % 7 = 0 ∧ 5 - 4 = 1 ∧
    ∀ t : Nat, 28 ≤ t*7 ↔ 4 ≤ t := by
  refine ⟨rfl,rfl,rfl,?_⟩
  intro t
  omega

/-!
*Exercise 15.3.* A ride costs eight tokens. You have $`35`. After as many rides as possible, how many more tokens would buy one extra ride?

*Hint.* Find what you keep. Then count up to eight.

*Solution 15.3.* Four rides use $`32` tokens. You keep three. You need five more because $`3+5=8`. The three tells what you have. The five tells what you still need.

*Lean.* extraRide.
-/

theorem extraRide :
    35 / 8 = 4 ∧ 4 * 8 = 32 ∧ 35 % 8 = 3 ∧
    3 + 5 = 8 ∧ 35 + 5 = 5 * 8 := by
  decide +kernel

/-!
*Exercise 15.4.* A class goes to the fair by boat and comes home by bus. The boat takes six children per trip and makes four trips. The bus takes seven children per trip and makes three trips. Each child rides once each way.

The drivers count all the empty seats on all their trips. Together they count five empty seats. How many children went to the fair?

*Hint.* Find how many seats the drivers offered altogether. Once you take away the empty seats, how many times have you counted each child?

*Solution 15.4.* The boat offered $`4\times6=24` seats. The bus offered $`3\times7=21`. Together they offered $`45`. Take away five empty seats to get $`40` rides.

Each child took two rides. That gives $`40\div2=20` children. Check with the seats. Twenty children left four seats empty on the boat and one on the bus. Four and one make five!

*Lean.* driverPuzzle.
-/

theorem driverPuzzle :
    4*6 = 24 ∧ 3*7 = 21 ∧ 24+21 = 45 ∧
    45-5 = 40 ∧ 40/2 = 20 ∧
    24-20 = 4 ∧ 21-20 = 1 ∧ 4+1 = 5 ∧
    ∀ n : Nat, n ≤ 21 →
      (24-n) + (21-n) = 5 → n = 20 := by
  refine ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,?_⟩
  intro n room empty
  omega

end S3.Shares

/-!
# 16. Open the bundles
-/

namespace S3.Workshop

/-!
Four friends are making paper lanterns for the school fair. There are 72 strips of colored paper. Seven bundles hold ten strips each. Two more strips lie loose on the table.

How could the friends share the strips without counting them out one at a time? Sketch four mats. Use a long line for a bundle and a dot for a loose strip.

## Start with the tens

*Example 16.1.* A fair share of the 72 strips is 18 for each friend.

*Proof.* Give one bundle to each friend. That takes four tens. Three bundles and two loose strips stay in the middle. Open those three bundles. Now you have 32 loose strips.

Put eight on each mat. Four eights use all 32. Each friend has a bundle of ten and eight loose strips. Check with multiplication. Four groups of 18 give back 72.

*Lean.* lanterns.

Keep a finger on the three bundles as you tell this story. What do they look like after you open them? Where did the two loose strips go?
-/

theorem lanterns :
    7 * 10 + 2 = 72 ∧ 7 - 4 = 3 ∧
    3 * 10 + 2 = 32 ∧ 4 * 8 = 32 ∧
    10 + 8 = 18 ∧ 4 * 18 = 72 ∧
    72 / 4 = 18 ∧ 72 % 4 = 0 := by
  decide +kernel

/-!
## A different first gift

*Example 16.2.* Another team splits 72 into 60 and 12. Sharing those two piles among four friends works too.

*Proof.* Give each friend 15 strips from the first pile. Four groups of 15 use 60. Then give each friend three from the second pile. Four threes use 12. Each friend gets $`15+3=18`. Both piles are empty.

*Lean.* secondGift.

*Theorem 16.3.* Give everyone the same first gift. Share the rest as evenly as possible. With at least one person, this gives the same share and the same leftovers as sharing the whole pile at once.

*Proof.* Picture one mat per person. Draw a line across each mat. Above the line, put the first gift. Below it, put the share from the second round. Every mat now has the same two counts, so every total is the same. The only pieces outside the mats are the leftovers from the second round. There are too few of those to give one more to everybody. The mats and these leftovers account for the whole pile.

*Lean.* twoRounds.
-/

theorem secondGift :
    60 + 12 = 72 ∧ 4 * 15 = 60 ∧
    4 * 3 = 12 ∧ 15 + 3 = 18 ∧
    60 / 4 + 12 / 4 = 72 / 4 := by
  decide +kernel

theorem twoRounds (people gift rest : Nat)
    (h : 0 < people) :
    (people * gift + rest) / people =
      gift + rest / people ∧
    (people * gift + rest) % people =
      rest % people ∧ rest % people < people :=
  ⟨Nat.mul_add_div h gift rest,
   Nat.mul_add_mod _ _ _, Nat.mod_lt rest h⟩

/-!
## Keep the scraps

*Example 16.4.* Two envelopes hold 14 stickers and ten stickers. Four people can get six each, even though the envelopes give only three and two each when we keep the leftovers apart.

*Proof.* The first envelope gives three apiece and leaves two. The second gives two apiece and leaves two. Push those two pairs together. Now there are four extra stickers, enough for one more each. Each person gets three, then two, then one. That makes six. All 24 stickers have a home.

*Lean.* stickers.
-/

theorem stickers :
    14 / 4 = 3 ∧ 14 % 4 = 2 ∧
    10 / 4 = 2 ∧ 10 % 4 = 2 ∧
    2 + 2 = 4 ∧ 3 + 2 + 1 = 6 ∧
    14 + 10 = 24 ∧ 24 / 4 = 6 ∧ 24 % 4 = 0 := by
  decide +kernel

/-!
*Figure 16. Share the bundles first.*

Cover the bottom half of each mat. Point to the tens you have already shared. Uncover the loose strips and count them on one mat.

## Exercises

*Exercise 16.1.* Share 84 tags among six tables. Give each table ten first. What happens next?

*Hint.* Count the tags still in your hand.

*Solution 16.1.* Six tens use 60. There are 24 left. Give each table four more. Each table gets 14 tags, and six groups of 14 give 84.

*Lean.* tableTags.

*Exercise 16.2.* Share 67 small bells among five lanterns. Keep the spare bells for tomorrow. Find the number on each lantern and the number to keep.

*Hint.* Take out five bundles of ten first.

*Solution 16.2.* Fifty bells go straight onto the lanterns. Of the 17 left, give three to each lantern. That uses 15. Each lantern has 13, and two stay in the box.

*Lean.* bells.

*Exercise 16.3.* Three children share 48 beads. Kai wants to use piles of 30 and 18. Luz wants 24 and 24. Which plan works without loose beads between rounds?

*Hint.* Check each pile against three.

*Solution 16.3.* Both work. Kai gives ten and then six to each child. Luz gives eight twice. Both ways use every bead and give each child 16.

*Lean.* beadPlans.

*Exercise 16.4.* Nia shares a pile among four children. She gives each child a bundle of ten, then some loose strips. She keeps three strips. The children each count 16 strips in all. How many were in the starting pile? Could one more strip have changed every child’s share?

*Hint.* Draw what lies on the four mats and what lies between them.

*Solution 16.4.* Each child has six loose strips beside the bundle. Four tens and four sixes give 64. Put back the three extras to get 67. With one more strip, the extras would make a group of four. Everyone could get 17 and nothing would remain.

*Lean.* oneMoreStrip.
-/

theorem tableTags :
    6 * 10 = 60 ∧ 84 - 60 = 24 ∧
    6 * 4 = 24 ∧ 84 / 6 = 14 ∧ 6 * 14 = 84 := by
  decide +kernel

theorem bells :
    5 * 10 = 50 ∧ 67 - 50 = 17 ∧ 5 * 3 = 15 ∧
    67 / 5 = 13 ∧ 67 % 5 = 2 := by
  decide +kernel

theorem beadPlans :
    3 * 10 = 30 ∧ 3 * 6 = 18 ∧ 3 * 8 = 24 ∧
    30 + 18 = 48 ∧ 24 + 24 = 48 ∧
    10 + 6 = 16 ∧ 8 + 8 = 16 ∧ 48 / 3 = 16 := by
  decide +kernel

theorem oneMoreStrip :
    16 - 10 = 6 ∧ 4 * 10 + 4 * 6 = 64 ∧
    4 * 16 + 3 = 67 ∧ 3 + 1 = 4 ∧
    (67 + 1) / 4 = 17 ∧ (67 + 1) % 4 = 0 := by
  decide +kernel

/-!
# 17. How many times as long?

Two children hear the same instructions through a noisy classroom door. “Make a tail for the kite,” says Jo. “I heard three longer.” “I heard three times as long,” says Sol.

Use a paper strip six squares long for the first tail. Draw what Jo heard. Draw what Sol heard. Be ready to explain what the three counts in each drawing.

## Copies or extra squares?

*Example 17.1.* Three squares longer than six squares gives nine squares. Three times as long as six squares gives 18.

*Proof.* For Jo, draw the starting six and add three single squares. Count the row. It has nine squares. For Sol, trace the starting strip three times, end to end. The ends land at six, twelve and eighteen. There are three copies in all, including the first.

*Lean.* tails.

The word “times” asks us to pick a unit to copy. Tap a single square. Now run your finger along a whole strip of six. Which one is Sol copying?
-/

theorem tails :
    6 + 3 = 9 ∧ 6 + 6 = 12 ∧
    6 + 6 + 6 = 18 ∧ 3 * 6 = 18 ∧
    9 ≠ 18 := by
  decide +kernel

/-!
## Finding the original strip

*Example 17.2.* A ribbon 28 squares long is four times as long as a bookmark. The bookmark is seven squares long.

*Proof.* Draw a bar of 28 squares. Group its squares into four equal parts. Each part needs seven squares because four sevens give 28. The bookmark matches one part. A quick check is to trace it across the bar and mark the ends at seven, fourteen, twenty-one and twenty-eight.

*Lean.* ribbon.

*Theorem 17.3.* Suppose a long strip is made of a known number of equal copies. If there is at least one copy, the total length tells us exactly how long a copy is.

*Proof.* Divide the total length into as many equal parts as there are copies. The copies already show one way to divide it evenly. Each copy has the size of one share. If two people suggest different lengths, both lengths would have to be that same share. So they must agree.

*Lean.* oneCopy.
-/

theorem ribbon :
    28 / 4 = 7 ∧ 4 * 7 = 28 ∧
    2 * 7 = 14 ∧ 3 * 7 = 21 := by
  decide +kernel

theorem oneCopy (copies a b : Nat)
    (h : 0 < copies)
    (same : copies * a = copies * b) :
    copies * a / copies = a ∧ a = b :=
  ⟨Nat.mul_div_cancel_left a h,
   Nat.mul_left_cancel h same⟩

/-!
## Finding the number of copies

*Example 17.4.* A path of 24 tiles is six times as long as a path of four tiles of the same size. It has 20 more tiles.

*Proof.* Lay a card four tiles long along the bigger path. Move it forward its own length until you reach the end. You can mark off six cards, because $`6\times4=24`. To find the extra tiles, line up the two paths and cover the matching first four. There are $`24-4=20` tiles beyond the short path.

*Lean.* twoQuestions.

Try asking a friend a question that has the answer six. Then ask one about the very same drawing that has the answer twenty.
-/

theorem twoQuestions :
    6 * 4 = 24 ∧ 24 / 4 = 6 ∧
    24 % 4 = 0 ∧ 24 - 4 = 20 := by
  decide +kernel

/-!
*Figure 17. Three extra squares or three copies.*

Trace the dark strip at the start of each row. Count extra squares in the middle row. Count whole strips in the last row.

## Exercises

*Exercise 17.1.* A short train has five cars. Another train has twice as many cars. How many cars must you add to the short train to match it?

*Hint.* Draw one copy under the other train.

*Solution 17.1.* The long train has two fives, or ten cars. Five match the short train, so you need five more cars.

*Lean.* trains.

*Exercise 17.2.* A long rope measures 36 hand spans. It is three times as long as a practice rope. Find the practice length in hand spans.

*Hint.* Use a strip for each copy. Let the same person measure both ropes.

*Solution 17.2.* Share the 36 spans among three strips. Ten spans each use 30. The last six give two more each. Each strip is twelve hand spans long.

*Lean.* rope.

*Exercise 17.3.* Can a 22-square row be made of whole copies of a five-square strip? How much farther would you need to go to finish the next copy?

*Hint.* Look just below and just above 22.

*Solution 17.3.* Four copies reach 20 and five reach 25. The row ends two squares into the next copy, so it needs three more squares.

*Lean.* longerRow.

*Exercise 17.4.* One animal has three times as many spots as another. Together they have 32 spots. Find the counts. Explain why dividing 32 by three would miss a group.

*Hint.* Give the animal with fewer spots one box. How many equal boxes will you need for both animals?

*Solution 17.4.* Draw one box for the smaller count and three for the larger one. All four boxes together hold 32 spots. Each box stands for eight. The animals have eight and 24 spots. Dividing by three would ignore the box that belongs to the first animal.

*Lean.* spotCheck, spotOnly.
-/

theorem trains : 2 * 5 = 10 ∧ 10 - 5 = 5 := by
  decide +kernel

theorem rope :
    3 * 10 = 30 ∧ 36 - 30 = 6 ∧
    6 / 3 = 2 ∧ 36 / 3 = 12 ∧ 3 * 12 = 36 := by
  decide +kernel

theorem longerRow :
    4 * 5 = 20 ∧ 5 * 5 = 25 ∧
    22 % 5 = 2 ∧ 25 - 22 = 3 ∧
    (∀ n : Nat, n * 5 ≠ 22) := by
  refine ⟨rfl, rfl, rfl, rfl, ?_⟩
  intro n
  omega

theorem spotCheck :
    32 / 4 = 8 ∧ 3 * 8 = 24 ∧ 8 + 24 = 32 ∧
    32 / 3 ≠ 8 := by
  decide +kernel

theorem spotOnly (a b : Nat)
    (copies : b = 3 * a) (both : a + b = 32) :
    a = 8 ∧ b = 24 := by
  omega

/-!
# 18. The badge maker

Lin has a stamp shaped like a moon, another shaped like a fish and another shaped like a leaf. She can press any one stamp onto a round card or a square card.

Can you draw every badge she can make? Choose just one stamp and one card for each badge. Turning a badge around does not make a new design.

## Give every badge a place

*Example 18.1.* Lin can make six different designs.

*Proof.* Draw a row for each stamp. In the moon row put a round card and a square card, each with a moon. Do the same for the fish and the leaf. That gives three rows of two.

Point to any design. Its stamp tells you the row, and its card tells you the column. There is exactly one place for that pair. So the grid shows every design once.

*Lean.* badgeList, badgeUnique.
-/

def pairs {A B : Type} (xs : List A) (ys : List B) :=
  xs.flatMap fun x => ys.map fun y => (x,y)

inductive Stamp where
  | moon | fish | leaf
  deriving DecidableEq

inductive Card where
  | round | square
  deriving DecidableEq

open Stamp Card

def badges := pairs [moon,fish,leaf] [round,square]

theorem badgeList :
    badges = [(moon,round),(moon,square),
      (fish,round),(fish,square),
      (leaf,round),(leaf,square)] ∧
    badges.length = 6 ∧ badges.Nodup := by
  decide +kernel

theorem badgeUnique (s : Stamp) (c : Card) :
    badges.count (s,c) = 1 := by
  cases s <;> cases c <;> decide

/-!
## The choice rule

*Theorem 18.2.* Make a list of first choices. Beside each one write the whole list of second choices. The number of entries you write is the number of first choices times the number of second choices.

*Proof.* Each first choice starts a row. Every row has the same length because we use the whole second list each time. With no first choices there are no rows. Each time we add a first choice we add one full row. This is exactly the equal-groups meaning of multiplication.

*Lean.* countPairs.

Check that your lists have no repeats if you want to count different designs. The rule counts places in the list. If you write the same stamp twice, two rows will show the same badges.
-/

theorem countPairs {A B : Type}
    (xs : List A) (ys : List B) :
    (pairs xs ys).length = xs.length * ys.length := by
  induction xs with
  | nil => simp [pairs]
  | cons x xs ih =>
    change (ys.map (fun y => (x,y)) ++
      pairs xs ys).length = _
    rw [List.length_append, List.length_map, ih]
    rw [List.length_cons, Nat.succ_mul, Nat.add_comm]

/-!
## When an option disappears

*Example 18.3.* The fish stamp is too wide for a round card. Lin now has five possible designs.

*Proof.* Cross out the fish on the round card. The fish row keeps one badge. The moon and leaf rows still have two each. Count $`2+1+2=5`. Crossing out the whole fish row would lose a badge that still fits.

*Lean.* wideFish.

*Example 18.4.* Lin finds a smaller fish stamp that fits both cards. She offers a red or a blue string with every one of her six designs. That gives twelve choices.

*Proof.* Lay out the six badges. Beside each one, draw a red string and a blue string. There are six pairs of strings, one pair for each badge. Six twos make twelve.

*Lean.* strings.
-/

def fits := badges.filter fun b =>
  decide (b ≠ (fish,round))

theorem wideFish :
    fits = [(moon,round),(moon,square),
      (fish,square),(leaf,round),(leaf,square)] ∧
    fits.length = 2 + 1 + 2 ∧ fits.length = 5 := by
  decide +kernel

theorem strings :
    (pairs badges [true,false]).length = 12 := by
  decide +kernel

/-!
*Figure 18. A place for every badge.*

Pick a row and a column. Name the badge where they meet. Which badge would you cross out if the fish stamp were too wide?

## Exercises

*Exercise 18.1.* Ari offers two kinds of bread and four fillings. You must choose one bread and one filling. Any filling will work. How many sandwiches could you choose from?

*Hint.* Put the breads down the side of a grid.

*Solution 18.1.* Draw four spaces in each of two rows. Each bread goes with four fillings. The two rows give eight choices.

*Lean.* sandwiches.

*Exercise 18.2.* A puppet can wear one of three hats. It can hold a bell, a flag or nothing. How many poses can you make?

*Hint.* Leave a place for the empty hand.

*Solution 18.2.* Each hat gets three poses. One is empty-handed. Three rows of three give nine poses.

*Lean.* puppets.

*Exercise 18.3.* You need one ticket and one ribbon to enter a game. Four ribbons are on the desk, but the tickets are gone. How many pairs can you make?

*Hint.* Try to start the ticket rows.

*Solution 18.3.* There are no tickets to start a row. Four choices in each of zero rows give zero pairs.

*Lean.* noTickets.

*Exercise 18.4.* A café offers four drinks with three snacks. One snack, toast, goes with every drink except juice. A new drink arrives that goes with all three snacks. How many pairs can the café offer now? A friend says the new list has fifteen. Find the extra pair.

*Hint.* Circle the juice row before you add the new row.

*Solution 18.4.* Juice has only two choices. The other three old drinks have three each. The old list has eleven pairs. The new drink adds three, making fourteen. Five full rows of three would include juice with toast. That is the extra pair.

*Lean.* cafe.
-/

theorem sandwiches : 2 * 4 = 8 := by decide

theorem puppets : 3 * (2 + 1) = 9 := by decide

theorem noTickets : 0 * 4 = 0 := by decide

theorem cafe :
    2 + 3 * 3 = 11 ∧ 11 + 3 = 14 ∧
    5 * 3 = 15 ∧ 15 - 1 = 14 := by
  decide +kernel

/-!
# 19. Inside and around

Cut twenty-four little squares from a sheet of squared paper. Or use a pencil to outline twenty-four squares that touch along their edges. Your job is to design a floor for a tiny stage.

One crew will lay square tiles. Another will fit narrow lights along the outside edge. A light is as long as one side of a tile. Do the crews need the same shopping list?

## Two ways to measure

The area counts the square units that cover a surface. The perimeter measures the distance all the way around it. Use the side of one square as your unit of length.

*Example 19.1.* A rectangle with four rows of six tiles has area 24 square units and perimeter 20 length units.

*Proof.* Start inside. Each of the four rows contains six squares. Four sixes make 24. Now start at a corner. Trace six edges along the top, four down the side, six across the bottom and four back up. You traced $`6+4+6+4=20` unit edges.

*Lean.* firstFloor.
-/

def area (rows width : Nat) := rows * width

def rim (rows width : Nat) :=
  width + rows + width + rows

theorem firstFloor :
    area 4 6 = 24 ∧ rim 4 6 = 20 := by
  decide +kernel

/-!
## Rearrange the same tiles

*Example 19.2.* A stage with three rows of eight uses the same 24 tiles. It needs two more lights than the first stage.

*Proof.* Count three groups of eight. They make 24. Walk around this floor. You walk eight, three, eight and three edges. That makes 22 edges, two more than 20.

*Lean.* narrowFloor.

Can you make both floors on the same sheet of paper? Color the inside of each one with the side of a crayon. Use just the point of a pencil to go around the edges.
-/

theorem narrowFloor :
    area 3 8 = area 4 6 ∧ area 3 8 = 24 ∧
    rim 3 8 = 22 ∧ rim 3 8 = rim 4 6 + 2 := by
  decide +kernel

/-!
## Add a row

*Theorem 19.3.* Start with a rectangle at least one tile wide and one row deep. Add a full row of the same width. Its area grows by the number of tiles in one row. Its perimeter grows by two units.

*Proof.* Leave all the old tiles in place. The new row adds exactly its own tiles to the count. Look at the old bottom edge. It is now inside the floor. The new bottom edge is just as long, so the lights from the old one can move straight down. The left and right edges each need one extra light.

*Lean.* growFloor.

*Example 19.4.* Growing the four-by-six stage by one row needs six extra tiles and two extra lights.

*Proof.* Each row has six tiles. The new area is $`24+6=30`. At the two sides, add one light each. The new perimeter is $`20+2=22`.

*Lean.* fifthRow.
-/

theorem growFloor (r w : Nat) :
    area (r+1) w = area r w + w ∧
    rim (r+1) w = rim r w + 2 := by
  constructor
  · exact Nat.succ_mul r w
  · unfold rim
    omega

theorem fifthRow :
    area 5 6 = 30 ∧ 30 = area 4 6 + 6 ∧
    rim 5 6 = 22 ∧ 22 = rim 4 6 + 2 := by
  decide +kernel

/-!
*Figure 19. Twenty-four tiles, two ways.*

Count the colored squares in each floor. Then follow the short red lights around each one. Include both edges at every corner.

## Exercises

*Exercise 19.1.* A mat has three rows of five squares. Find its area and perimeter.

*Hint.* Touch the squares first. Then trace the rim.

*Solution 19.1.* Three fives cover 15 square units. The four sides measure five, three, five and three, for a total of 16 length units.

*Lean.* mat.

*Exercise 19.2.* A rectangle has 28 tiles in four equal rows. How many lights fit along its top edge? How many are needed all around?

*Hint.* Find the width by sharing.

*Solution 19.2.* Divide 28 by four. Each row has seven tiles, so the top takes seven lights. Two sevens and two fours make 22 lights around the stage.

*Lean.* topEdge.

*Exercise 19.3.* Two floors use exactly 18 lights each. One has two rows of seven and one has four rows of five. Which covers more ground? By how much?

*Hint.* Check the edges before comparing the squares.

*Solution 19.3.* Both walks are 18 units long. The first floor covers 14 squares. The second covers 20. The second has six more squares.

*Lean.* sameRim.

*Exercise 19.4.* Make a rectangle with 24 tiles. You have only 20 lights and must light every outside edge. Can you make any shape besides the first stage? Treat a turn of the whole floor as the same shape.

*Hint.* Call the shorter side the number of rows. Could both sides be five or more?

*Solution 19.4.* Five rows of at least five would take at least 25 tiles. Try one, two, three and four rows. To use 24 tiles the widths must be 24, 12, eight and six. Those floors need 50, 28, 22 and 20 lights. Only four rows of six fit the budget.

*Lean.* floorList, floorOptions, onlyFloor.
-/

theorem mat :
    area 3 5 = 15 ∧ rim 3 5 = 16 := by decide

theorem topEdge :
    28 / 4 = 7 ∧ area 4 7 = 28 ∧
    rim 4 7 = 22 := by decide

theorem sameRim :
    rim 2 7 = 18 ∧ rim 4 5 = 18 ∧
    area 2 7 = 14 ∧ area 4 5 = 20 ∧
    area 4 5 = area 2 7 + 6 := by decide

theorem floorList :
    [(1,24),(2,12),(3,8),(4,6)].map
      (fun p => (area p.1 p.2, rim p.1 p.2)) =
    [(24,50),(24,28),(24,22),(24,20)] := by
  decide +kernel

theorem floorOptions (r w : Nat)
    (order : r ≤ w) (tiles : area r w = 24) :
    (r = 1 ∧ w = 24) ∨ (r = 2 ∧ w = 12) ∨
    (r = 3 ∧ w = 8) ∨ (r = 4 ∧ w = 6) := by
  unfold area at tiles
  have small : r < 5 := by
    by_cases h1 : 5 ≤ r
    · have h2 : 5 ≤ w := by omega
      have := Nat.mul_le_mul h1 h2
      omega
    · omega
  match r with
  | 0 | 1 | 2 | 3 | 4 => omega
  | _ + 5 => omega

theorem onlyFloor (r w : Nat)
    (order : r ≤ w) (tiles : area r w = 24)
    (budget : rim r w ≤ 20) : r = 4 ∧ w = 6 := by
  have := floorOptions r w order tiles
  unfold rim at budget
  omega

/-!
# 20. The lantern show

It is time for the school fair. The lanterns hang above the little stage. The badge maker has a box of ribbons. You have a job at the door.

The hall has seven rows of eight seats. The children who run the lights need four of those seats. Every visitor needs one seat, one badge and one paper star. Your team has to decide when to stop selling tickets.

## Save the crew’s seats

*Example 20.1.* The hall can take 52 visitors.

*Proof.* Seven rows of eight make 56 seats. Put a sign on each of the four seats for the lighting crew. That leaves $`56-4=52` places for visitors. Check by adding the four signs back to the 52 open places. All 56 seats are accounted for.

*Lean.* hall.

*Example 20.2.* Nine families of five visitors have booked. Then two families of three book. The hall can seat them all, with space for one more visitor.

*Proof.* The nine families need $`9\times5=45` places. The two smaller families need $`2\times3=6`. A total of 51 visitors have booked. You have 52 visitor seats, so one stays free.

*Lean.* bookings.

Use a square of paper for each family. Write its size on the square. Where on your paper would you put the lighting crew? Keep them separate from the families.
-/

def seats := 7 * 8
def capacity := seats - 4
def guests := 9 * 5 + 2 * 3

theorem hall :
    seats = 56 ∧ 4 ≤ seats ∧ capacity = 52 ∧
    capacity + 4 = seats := by decide

theorem bookings :
    9 * 5 = 45 ∧ 2 * 3 = 6 ∧
    guests = 51 ∧ guests + 1 = capacity := by
  decide +kernel

/-!
## Prepare the welcome table

*Example 20.3.* Badges come on sheets of six. Eight full sheets are too few for 51 visitors. Nine sheets are enough, with three badges to spare.

*Proof.* Count eight sixes to reach 48. Three people would still be waiting. One more sheet brings the count to 54. Give out 51 and you have three left. Taking fewer than eight sheets could only leave more people waiting.

*Lean.* badgeSheets, sheetsNeeded.

*Example 20.4.* There are 17 paper stars in each of three colors. There is exactly one star per booked visitor.

*Proof.* Lay the stars in three long rows. Three tens make 30, and three sevens make 21. Together they give 51 stars. Pair each visitor with a star. There are no extras.

*Lean.* starsReady.
-/

theorem badgeSheets :
    8 * 6 = 48 ∧ guests - 48 = 3 ∧
    9 * 6 = 54 ∧ 54 - guests = 3 := by decide

theorem sheetsNeeded (s : Nat) :
    (guests ≤ s * 6 ↔ 9 ≤ s) ∧
    (s < 8 → 3 < guests - s * 6) := by
  unfold guests
  omega

theorem starsReady :
    3 * 10 = 30 ∧ 3 * 7 = 21 ∧
    30 + 21 = 51 ∧ 3 * 17 = guests := by decide

/-!
*Figure 20. A seat for the last visitor.*

The letter L marks a seat for the lighting crew. Find the seat with the question mark. What else must be ready before you can offer it?

## Exercises

*Exercise 20.1.* The team has made two more stars. One visitor arrives without a booking. Can you let that person in? How many badges and stars will be left?

*Hint.* Check seats, badges and stars separately.

*Solution 20.1.* Visitor 52 fits the last seat. You have 54 badges and 53 stars. After welcoming everyone you keep two badges and one star.

*Lean.* lastSeat.

*Exercise 20.2.* The hall is now full. You give every visitor two glow sticks. One box holds 50 sticks. Can two boxes supply everyone?

*Hint.* Compare a row of 52 sticks with a row of 50.

*Solution 20.2.* Two rows of 52 need 104 sticks. Two boxes give 100, so you need four more. If you can only take whole boxes, open a third. Count the first hundred as two fifties.

*Lean.* glow.

*Exercise 20.3.* After the show the 52 visitors leave in groups of at most eight. Find the fewest groups. Give two different plans using that many groups.

*Hint.* A group near the end need not be full.

*Solution 20.3.* Six full groups take only 48 visitors, so we need at least seven. Send six groups of eight and one of four. Or send five groups of eight and two of six. Both ways move all 52 in seven groups.

*Lean.* exits, groupBound, exitMinimum.

*Exercise 20.4.* The door log for the original bookings has a tear. Only two numbers survive. There were eleven families and 51 visitors. Every family had either three or five visitors. Can you recover both family counts from those clues alone?

*Hint.* Pretend every family had three visitors. How many extra visitors does a family of five bring?

*Solution 20.4.* Eleven threes would give just 33 visitors. There are 18 more to explain. Changing a three to a five adds two. The 18 extras need exactly nine changes. Nine families had five visitors, leaving two families with three. Count again to check. Nine fives and two threes give 51, and nine plus two gives eleven.

*Lean.* rebuildLog, onlyLog.
-/

theorem lastSeat :
    guests + 1 = capacity ∧ 3 * 17 + 2 = 53 ∧
    54 - capacity = 2 ∧ 53 - capacity = 1 := by
  decide +kernel

theorem glow :
    capacity * 2 = 104 ∧ 2 * 52 = 104 ∧
    2 * 50 = 100 ∧ 104 - 100 = 4 ∧
    100 < 104 ∧ 104 ≤ 3 * 50 := by decide

theorem exits :
    6 * 8 = 48 ∧ 48 < capacity ∧
    6 * 8 + 4 = capacity ∧ 6 + 1 = 7 ∧
    5 * 8 + 2 * 6 = capacity ∧ 5 + 2 = 7 := by
  decide +kernel

theorem groupBound (xs : List Nat)
    (size : ∀ x ∈ xs, x ≤ 8) :
    xs.sum ≤ xs.length * 8 := by
  induction xs with
  | nil => simp
  | cons y ys ih =>
    have first := size y (by simp)
    have rest := ih (by
      intro x hx
      exact size x (List.mem_cons_of_mem _ hx))
    rw [List.sum_cons, List.length_cons]
    omega

theorem exitMinimum (groups : List Nat)
    (size : ∀ n ∈ groups, n ≤ 8)
    (allLeft : groups.sum = capacity) :
    7 ≤ groups.length := by
  have := groupBound groups size
  unfold capacity seats at allLeft
  omega

theorem rebuildLog :
    11 * 3 = 33 ∧ 51 - 33 = 18 ∧ 5 - 3 = 2 ∧
    18 / 2 = 9 ∧ 11 - 9 = 2 ∧
    9 + 2 = 11 ∧ 9 * 5 + 2 * 3 = 51 := by decide

theorem onlyLog (big small : Nat)
    (count : big + small = 11)
    (attend : big * 5 + small * 3 = 51) :
    big = 9 ∧ small = 2 := by
  omega

end S3.Workshop

/-!
# Reading the Lean notebook

This notebook gives an adult reader a second way to examine the mathematics in the stories. It can also be used to show an older learner what a computer checks in a proof. Begin with a single question from a lesson the child knows well. Use its small notebook reference to find the right chapter and name.

## Match the objects to the claim

In Chapter 16, find the name lanterns. There is a statement about seven tens and two extra pieces. Follow it with the bundles on the four mats. Locate the number of unopened bundles, the count of loose strips, the share and the leftover count. The symbol $`\wedge` joins conditions that all need to hold.

The formal source uses Nat for whole numbers beginning at zero. Its multiplication sign is an asterisk. For a positive divisor, the slash returns the number of complete groups and the percent sign gives the remainder. Read the book’s division questions with that convention in mind. The classroom meaning of division requires a positive divisor. Lean also defines operations at zero, so check the hypotheses before using a rule.

## Try a rule in another setting

Look for twoRounds. The inputs stand for a number of people, the initial gift per person and the remaining pile. The condition on the number of people appears before the claim. The letters stay in the proof. The argument applies to any counts that meet the condition. By contrast, lanterns is a check of the particular numbers in one scene.

At the badge table, read badgeList and badgeUnique together. Find a card shape in one list and a stamp in another. Look at the pairs that the program writes down. The first check records the list and tests for duplicates. The second asks about an arbitrary stamp and an arbitrary card. If you add another stamp to the story, both the description of possible stamps and the list offered by the shop need attention.

## What is checked?

The word theorem introduces a formal statement and its proof. Some proofs calculate a result directly. Others rewrite expressions with rules already proved in Lean, or use an arithmetic procedure such as omega. The kernel checks the evidence produced by these methods.

The files accompanying the book include a map from each worked result or solution to its formal declarations, with source lines and print pages. The dependency report records which axioms occur in those proofs. These records help a reviewer ask a separate question. Did the formal statement capture what the story meant?

For instance, the check for the lighting budget in Chapter 19 takes a rectangular floor and a count of unit edges as its model. If a child draws a floor with a hole, ask where extra lights would have to go. The child has changed the problem. Try writing the new question in words before attempting a new formal statement.

# Subject index

Entries give chapter and section in reading order. In the print edition, the links give page numbers.

adding a row · 6.1, 6.2, 8.2, 9.2

adding equal groups · 1.1, 1.2, 2.2

area · 19.1, 19.3

arrays, splitting · 6.1, 6.2, 6.3

arrays · 3.1, 3.2, 3.3

backward jumps · 12.1, 12.3

badges · 18.1, 18.3, 20.2

baskets · 4.1, 4.2

bundles of ten · 10.2, 10.3

bundles · 12.1, 12.2, 16.1, 16.4

checking a remainder · 14.2

checking by adding back · 8.1, 8.3

checking by multiplying · 11.2, 12.2

choices · 18.2, 18.4

choosing a cut · 6.3, 6.4

choosing the right answer · 15.2, 15.4

column labels · 9.1, 9.2, 9.4

columns · 3.1, 3.2

copies of a strip · 17.1, 17.2

counting by fives · 3.1, 5.2

counting by tens · 5.2, 5.3

counting by threes · 2.1, 2.4, 3.2

counting by twos · 2.3, 5.1, 5.3

counting corners twice · 3.4

counting groups · 1.1, 1.3, 2.2, 12.1, 12.2, 12.3

counting in parts · 6.2, 8.2, 10.1

crew seats · 20.1

division by zero · 13.2

division sign · 11.1

divisor · 13.2

doubling, keeping track · 7.2, 7.3

doubling · 5.1, 5.3, 7.1, 7.2

eight groups · 7.1, 7.2

empty groups · 4.1, 4.3

empty seats · 15.1, 15.4

equal first gifts · 16.2

equal jumps · 2.1, 2.2

equal shares · 11.1, 11.2

extra group of five · 5.2, 5.3

extra groups · 8.2, 8.3, 10.1

fact family · 13.1, 13.3

factoring a floor · 19.4

factors, missing · 9.3, 9.4

finding a number of copies · 17.3

finding a single share · 17.2

five and two groups · 8.2

fixing an unequal group · 1.1, 1.3

floor lights · 19.1, 19.2

four equal rows · 3.4

four groups · 7.1, 7.2

full bags · 14.1, 15.2

full trips · 15.1, 15.3

group size · 1.1, 1.2, 2.2, 12.1, 12.2, 14.3

groups of different sizes · 20.3

groups of ten · 10.2, 10.3

hand spans · 17.4

handprints · 5.2, 5.3

hidden rows · 3.4

hundred seats · 10.4

landing numbers · 2.1, 2.3, 2.4

leftovers from two piles · 16.3

leftovers · 14.1, 15.2, 15.4

length units · 19.1

lights on the rim · 19.2

matching pairs · 7.1, 7.2, 8.3

missing family counts · 20.3

missing objects · 3.3

missing share · 11.3

multiplication sign · 2.2, 4.3

multiplicative comparison · 17.1, 17.3

neighbors in a table · 9.2, 9.4

nine groups · 8.1, 8.3

one group · 4.2

one in each group · 4.2, 4.3

one possible answer · 14.2

order of factors · 2.2, 2.4, 3.2

pairs of choices · 18.1, 18.2

pairs · 5.1, 5.2

perimeter · 19.1, 19.3

product · 9.1

quarter turn · 3.2, 3.4

quotient · 14.1, 14.3

rectangles · 19.1, 19.4

regrouping · 10.2, 10.3

remainder · 14.1, 14.2, 14.3

repeated addition · 1.2, 1.3, 2.2

repeated subtraction · 12.1

rounding up · 15.3, 15.4

rounds of sharing · 11.1, 11.3

row labels · 9.1, 9.2, 9.4

rows · 3.1, 3.2, 3.3

same total · 1.1, 1.3, 2.2, 3.2

seven groups · 8.2, 8.3

sharing equally · 11.1, 12.2

sharing in stages · 16.2

sharing zero · 13.2, 13.3

shopping for supplies · 20.2

six groups · 6.2, 6.3

skip counting · 2.1, 2.3, 5.1, 5.2

square arrays · 13.3

square array · 3.4

square units · 19.1

taking away one group · 8.1, 8.3

tens and ones · 10.1, 10.2, 10.3

three groups · 6.1, 6.3

times as long · 17.1

times sign · 2.2, 4.3

times table · 9.1, 9.2, 9.3

turning an array · 13.1

two meanings of division · 12.2

two-digit numbers · 10.1, 10.3, 10.4

two-step division · 16.1, 16.4

zero choices · 18.4

zero full groups · 14.3

zero groups · 4.1

zero remainder · 14.3, 15.3

zero row · 9.4

zero rule · 4.1, 4.3

-/
