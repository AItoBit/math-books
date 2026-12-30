import Std

set_option doc.verso true
set_option doc.verso.suggestions false
set_option warningAsError true

/-!
# Adding and Subtracting

Number stories to 100

AItoBit Mathematics Series · Elementary · S2 · Working edition

# Preface

This book belongs beside a pile of counters, a pencil and a friend. A handful of paper squares will do. If you know how to count to 100, you are ready to begin.

## A game to play on every page

One player reads a problem aloud. The other makes a picture. Before you work out the answer, point to each thing you have drawn. Say which words in the story made you draw it.

Now cover the part that starts with “Proof.” Decide on an answer. Tell your partner how to check it. Uncover the page and see whether the book used your idea. If your ways were different, try each other’s ways.

A proof is an explanation that leaves your partner with a way to be sure. The best question to ask is often a tiny one. “Which group did you count?” “Where did that ten come from?” “What was under your hand?”

## Where to start

In Chapters 1 to 4 you will put buttons on a shelf, make a frog hop and learn a trick for building a ten. Keep the same counters for Chapters 5 to 8. You will hide some, take some away and match them in rows.

In Chapters 9 to 12, tie things into bundles of ten. You will open a bundle when a problem calls for loose ones. Chapters 13 to 16 put you in charge of a shop and a ferry. Bring paper for your price tags and your passenger list.

There are four challenges at the end of each chapter. Fold a sheet of paper over the page. Slide it down to see a hint if you get stuck. After you finish, slide it down again to read the solution. It is fine to stop for the day after one good puzzle.

## A note for the grown-up

The child’s route runs through Chapter 16. The short proof notes point to a separate Lean 4 notebook for an adult or a curious older reader. Each check has a name. In the digital editions, follow the chapter link to see the code. On paper, turn to the matching section of the notebook.

Read a problem once without looking at the solution. Give the child time to show a method before asking for a written number sentence. A finger, a drawing or a row of blocks can carry the explanation. Ask the child to make the same move with a different starting number.

For subtraction stories, ask the child to show what is available before removing anything. Lean’s natural number subtraction stops at zero. Our stories ask whether a proposed action is possible before treating a remainder as a count. In the final chapters, this distinction matters at a shelf, on a bus and aboard a ferry.
-/

/-!
# 1. How many altogether?
-/

namespace S2.Join

/-!
Make a little shop on a piece of paper. Draw two trays and a long shelf. Find some buttons, or draw little circles for buttons. You can use two colors. Ask a friend to look after one tray while you look after the other.

When the shop opens, all the buttons go on the shelf. How will you tell a customer how many there are? Try to find a way to keep track, even if your buttons all look alike.

## Two trays and one shelf

The word “add” tells us to find a total. The total tells how many there are altogether. We read the sign $`+` as “plus.” We read the sign $`=` as “equals.” It means the amounts on the two sides are the same.

*Example 1.1.* Mia has three red buttons on one tray and two blue buttons on the other. She puts them in one line on the shelf. How many buttons go on the shelf?

*Proof.* Touch the red buttons one by one as you say “one, two, three.” Keep going as you touch the two blue buttons. Say “four, five.” You touched each button once. There are five buttons altogether.

Write $`3+2=5`. Read it aloud as “three plus two equals five.” Point to the buttons that belong to the three. Now point to the buttons that belong to the two. Run your finger under the whole line to show what the five means.

*Lean.* shelfLine, shelfCount.
-/

inductive Color where
  | red
  | blue

open Color

def shelf {A : Type} (left right : List A) :=
  left ++ right

def reds : List Color := [red, red, red]
def blues : List Color := [blue, blue]

theorem shelfLine :
    shelf reds blues =
    [red, red, red, blue, blue] := by
  rfl

theorem shelfCount :
    reds.length = 3 ∧ blues.length = 2 ∧
    (shelf reds blues).length = 5 ∧
    3 + 2 = 5 := by
  decide

/-!
*Theorem 1.2.* If you put two groups in one line, the number in the line is the first count plus the second count. Use each object exactly once.

*Proof.* Imagine the first group is empty. The line has just the second group. Its count is zero plus the count of that group.

Now put one object at the front. The first count goes up by one. The whole line grows by one too. Keep putting back one object at a time. The counts keep matching all the way to your full first group. It works for any two trays.

*Lean.* countShelf.
-/

theorem countShelf {A : Type} (xs ys : List A) :
    (shelf xs ys).length =
    xs.length + ys.length := by
  unfold shelf
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.cons_append, List.length_cons, ih]
    rw [List.length_cons, Nat.succ_add]

/-!
## When a tray is empty

*Example 1.3.* Put four buttons on the first tray. Leave the other tray empty. How many buttons go on the shelf? What if the empty tray comes first?

*Proof.* Slide the four buttons onto the shelf. There is nothing to slide from the empty tray. You have four, so $`4+0=4`. Try it the other way. Start with the empty tray, then slide the four buttons over. The shelf still gets four. That gives $`0+4=4`.

*Lean.* emptySide, fourAndNone.
-/

theorem emptySide {A : Type} (xs : List A) :
    shelf xs [] = xs ∧ shelf [] xs = xs ∧
    xs.length + 0 = xs.length ∧
    0 + xs.length = xs.length := by
  simp [shelf]

theorem fourAndNone :
    4 + 0 = 4 ∧ 0 + 4 = 4 := by
  decide

/-!
*Example 1.4.* A customer takes a picture of the five buttons in Example 1.1. Mia moves the blue group to the front. Can the customer still use the picture to tell how many there are?

*Proof.* Yes. In the picture the red buttons come first, so the count is $`3+2=5`. On the shelf the blue buttons come first. Count two blue buttons and then the three red ones. That gives $`2+3=5`. The colors start in a different order, but both lines have five buttons.

*Lean.* switchedCount, blueFirst.
-/

theorem switchedCount {A : Type} (xs ys : List A) :
    (shelf xs ys).length =
    (shelf ys xs).length := by
  rw [countShelf, countShelf, Nat.add_comm]

theorem blueFirst :
    shelf blues reds =
    [blue, blue, red, red, red] ∧
    (shelf blues reds).length = 5 ∧
    2 + 3 = 5 := by
  exact ⟨rfl, by decide, by decide⟩

/-!
*Figure 1. Buttons on the shelf.*

Touch the buttons as you count. Trace the part of the line that came from each tray.

## Exercises

*Exercise 1.1.* Draw two stars on a card and four more stars on a second card. Write an addition for the stars. Can you write it with the total first?

*Hint.* Sweep your hand over both cards to show the total.

*Solution 1.1.* The first two stars take you to two. Touch the other stars and say “three, four, five, six.” Write $`2+4=6`. With the total first you can write $`6=2+4`. Both sides still show six stars.

*Lean.* stars.
-/

theorem stars :
    2 + 4 = 6 ∧ 6 = 2 + 4 := by
  decide

/-!
*Exercise 1.2.* Jo counts five shells in a box and three shells in a bag. Jo writes $`5+3=9`. Check the answer. What count would Jo get by touching one shell twice?

*Hint.* Move each shell to a clean sheet of paper after counting it.

*Solution 1.2.* The box gives five. The bag gives “six, seven, eight.” The right total is eight. One extra touch would give nine counts for eight shells. Write $`5+3=8`.

*Lean.* extraTouch, shells.
-/

theorem extraTouch (a b : Nat) :
    a + b < a + b + 1 := by
  omega

theorem shells :
    5 + 3 = 8 ∧ 5 + 3 ≠ 9 ∧
    5 + 3 + 1 = 9 := by
  decide

/-!
*Exercise 1.3.* A tray is covered. The other tray holds seven buttons. There are seven altogether. What is under the cover?

*Hint.* Try putting just one button under the cover. Check the total.

*Solution 1.3.* One more would give eight. Any bigger group would also give too many. The covered tray must be empty. Check with $`7+0=7`.

*Lean.* hiddenTray, sevenButtons.
-/

theorem hiddenTray (shown hidden : Nat) :
    shown + hidden = shown ↔ hidden = 0 := by
  omega

theorem sevenButtons :
    7 + 1 = 8 ∧ 7 + 0 = 7 ∧
    ∀ n : Nat, 0 < n → 7 < 7 + n := by
  refine ⟨rfl, rfl, ?_⟩
  intro n h
  omega

/-!
*Exercise 1.4.* Make four little cards. Draw no dots on one card, two dots on the next, six dots on the next and eight dots on the last. Write a small zero in the corner of the empty card so you know it belongs in the game.

Give two cards to each of two players. Can you make both players have the same number of dots? Use every card once. Could you do it another way by changing the partner of the zero card?

*Hint.* Give the first player the zero card. Try each of the other cards beside it. Check the two cards left for the second player each time.

*Solution 1.4.* With zero and two, the first player has two dots. Six and eight give the other player fourteen. With zero and six, the scores are six and ten. Try zero and eight. Now $`0+8=8` and $`2+6=8`. Both players have eight dots. We tried every partner for zero. Only the eight card works.

*Lean.* dotScores, onlyPartner.
-/

theorem dotScores :
    0 + 2 = 2 ∧ 6 + 8 = 14 ∧
    0 + 6 = 6 ∧ 2 + 8 = 10 ∧
    0 + 8 = 8 ∧ 2 + 6 = 8 := by
  decide

theorem onlyPartner (p a b : Nat)
    (deal : (p = 2 ∧ a = 6 ∧ b = 8) ∨
      (p = 6 ∧ a = 2 ∧ b = 8) ∨
      (p = 8 ∧ a = 2 ∧ b = 6)) :
    0 + p = a + b ↔ p = 8 := by
  omega

/-!
# 2. A frog on a number line

Draw a path for a paper frog. Make a long line with little marks the same distance apart. Write zero under the first mark. Write one under the next, then two, and keep going to fifteen. Put your frog on a mark. Ask a friend to call out a number of hops.

For each hop, move to the very next mark on the right. Say the number where the frog lands. Your friend can tap a pencil once for each landing. Who will keep track of where the frog is? Who will keep track of how many hops it has made?

## Start, hop, land

*Example 2.1.* Start on six and make three hops. Where do you land?

*Proof.* Put the frog on six. Keep it there while your friend gets ready to tap. The first hop lands on seven. Tap once. The next hop lands on eight. Tap again. The last hop lands on nine. That is the third tap. Our frog finishes on nine, so $`6+3=9`.

Try drawing a little arch over each hop. Count the arches with your pencil. Point to the six and say “start.” Then point to the landing marks and say “seven, eight, nine.”

*Lean.* threeHops.
-/

def finish : Nat → Nat → Nat
  | start, 0 => start
  | start, n+1 => finish (start+1) n

def landings : Nat → Nat → List Nat
  | _, 0 => []
  | start, n+1 =>
    (start+1) :: landings (start+1) n

theorem threeHops :
    landings 6 3 = [7, 8, 9] ∧
    (landings 6 3).length = 3 ∧
    finish 6 3 = 9 ∧ 6 + 3 = 9 := by
  decide

/-!
*Theorem 2.2.* Start on any counting number or on zero. After some hops to the right, your finishing number is the start plus the number of hops.

*Proof.* With no hops you stay on the starting number. There are no landings to call out.

For a longer trip, make one hop first. The starting number goes up by one, and you have one fewer hop left. One hop has moved from your list of jobs to your frog's position. The total of the position and the hops left stays the same. Keep doing this until there are no hops left. The number under the frog is the total you wanted. Each hop gave you one landing to call out.

*Lean.* tripEnd, tapCount.
-/

theorem tripEnd (start n : Nat) :
    finish start n = start + n := by
  induction n generalizing start with
  | zero => rfl
  | succ n ih =>
    rw [finish, ih]
    omega

theorem tapCount (start n : Nat) :
    (landings start n).length = n := by
  induction n generalizing start with
  | zero => rfl
  | succ n ih =>
    rw [landings, List.length_cons, ih]

/-!
## Which number goes under the frog?

*Example 2.3.* Sam wants to add $`2+8`. Can Sam do it with just two hops?

*Proof.* Start on eight. Hop to nine and then to ten. That gives $`8+2=10`. Check the other way. From two, say “three, four, five, six, seven, eight, nine, ten.” Both trips end at ten. The first trip takes two hops and the second takes eight.

*Lean.* samTrips.
-/

theorem samTrips :
    landings 8 2 = [9, 10] ∧
    landings 2 8 = [3,4,5,6,7,8,9,10] ∧
    finish 8 2 = 10 ∧ finish 2 8 = 10 ∧
    2 + 8 = 10 ∧ 8 + 2 = 10 := by
  decide

/-!
*Theorem 2.4.* To add two numbers, you can start on the larger number and hop the smaller number of times. You get the same total and never need more hops than the other way around.

*Proof.* Think of the two numbers as groups of buttons. Joining the groups gives the same count in either order. Theorem 2.2 tells us each trip ends at that count. One trip uses the smaller number of hops. The other uses the larger number. If the numbers are equal, either choice takes the same number of hops.

*Lean.* twoOrders, countOn.
-/

theorem twoOrders (a b : Nat) :
    finish a b = finish b a := by
  rw [tripEnd, tripEnd, Nat.add_comm]

theorem countOn (a b : Nat) :
    finish (max a b) (min a b) = a + b ∧
    min a b ≤ max a b := by
  rw [tripEnd]
  omega

/-!
*Figure 2. Three hops from six.*

Put a finger on the starting spot. Each time you lift and land, say the next number.

## Exercises

*Exercise 2.1.* A frog sits on five. Lee needs four hops and says “five, six, seven, eight.” Check Lee's trip and fix it.

*Hint.* Hold up one finger only when the frog lands somewhere new.

*Solution 2.1.* Five is the start. Lee counted only three landings after five. The four landings should be six, seven, eight and nine. One more arch from eight to nine fixes the trip. Write $`5+4=9`.

*Lean.* leesTrip.
-/

theorem leesTrip :
    landings 5 3 = [6,7,8] ∧
    landings 5 4 = [6,7,8,9] ∧
    finish 5 4 = 9 ∧ 5 + 4 = 9 := by
  decide

/-!
*Exercise 2.2.* Add $`0+12` with as few hops as you can. How many taps will your friend make?

*Hint.* Say which number is larger before you put the frog down.

*Solution 2.2.* Start on twelve. The smaller number is zero. Make no hops and no taps. The frog is still on twelve. The total is twelve even though the room was quiet.

*Lean.* quietTrip.
-/

theorem quietTrip :
    landings 12 0 = [] ∧ finish 12 0 = 12 ∧
    0 + 12 = 12 ∧ 0 ≤ (12 : Nat) := by
  decide

/-!
*Exercise 2.3.* A frog starts on nine and stops on thirteen. How many hops did it make? Could another number of forward hops work?

*Hint.* Trace the arches from nine. Use a separate finger to count the hops.

*Solution 2.3.* The frog lands on ten, eleven, twelve and thirteen. That takes four hops. Fewer hops stop too soon. More hops go past thirteen. Four is the only number that works.

*Lean.* findHops.
-/

theorem findHops :
    landings 9 4 = [10,11,12,13] ∧
    ∀ n, finish 9 n = 13 ↔ n = 4 := by
  refine ⟨rfl, ?_⟩
  intro n
  rw [tripEnd]
  omega

/-!
*Exercise 2.4.* Two frogs want to meet at the same flower. Pip starts on four and Dot starts on seven. You have two hop cards. One says “three hops” and the other says “six hops.” Give one card to each frog. Both frogs must use all their hops, going to the right. Where should you draw the flower?

*Hint.* Try each way of giving out the cards. Use a different pencil color for each frog. Look at where the two paths end.

*Solution 2.4.* Give Pip the three card first. From four, Pip lands on five, six and seven. Dot takes six hops from seven and ends on thirteen. They miss each other.

Swap the cards and put the frogs back at their starts. Now Pip lands on five, six, seven, eight, nine and ten. Dot lands on eight, nine and ten. Draw the flower at ten. Check the two trips with $`4+6=10` and $`7+3=10`. The frog that started farther back needed the longer trip.

*Lean.* missedFlower, meetAtTen.
-/

theorem missedFlower :
    landings 4 3 = [5,6,7] ∧
    finish 4 3 = 7 ∧ finish 7 6 = 13 ∧
    finish 4 3 ≠ finish 7 6 := by
  decide

theorem meetAtTen :
    landings 4 6 = [5,6,7,8,9,10] ∧
    landings 7 3 = [8,9,10] ∧
    finish 4 6 = 10 ∧ finish 7 3 = 10 ∧
    4 + 6 = 10 ∧ 7 + 3 = 10 ∧
    4 < 7 ∧ 3 < 6 := by
  decide

/-!
# 3. Fill a ten-frame

Draw two rows of five little boxes. Give each box room for one counter. This is a ten-frame. Make some paper counters in two colors. If you have just one color, draw a star on some counters to tell the groups apart.

Put your first group in the frame. Start at the top left. Fill the top row before you start the next row. Leave the second group to the side. Look at the empty boxes. Can you tell how many counters will fit before you touch the second group?

## What fits and what stays out?

*Example 3.1.* There are eight green counters in the frame and five yellow counters beside it. Find $`8+5`.

*Proof.* Look at the bottom row. Three boxes have green counters and two are empty. Slide two yellow counters into those boxes. Circle the yellow counters still outside with your finger. There are three.

Say how you broke the five apart. “Two went in and three stayed out.” Check with $`2+3=5`. In the frame you have $`8+2=10`. Now add just the three outside. Ten and three make thirteen. So $`8+5=13`.

*Lean.* greenAndYellow.
-/

def spaces (inside : Nat) := 10 - inside

def leftOut (inside beside : Nat) :=
  beside - spaces inside

theorem greenAndYellow :
    5 + 3 = 8 ∧ spaces 8 = 2 ∧
    leftOut 8 5 = 3 ∧ 2 + 3 = 5 ∧
    8 + 2 = 10 ∧ 10 + 3 = 13 ∧
    8 + 5 = 13 := by
  decide

/-!
*Theorem 3.2.* If you have enough counters beside the frame to fill all the spaces, the total is ten plus the number left outside.

*Proof.* Split the second group into a group that fits and a group that stays outside. Push the group that fits right up against the first group. You have kept every counter. You have only changed where you put the break between groups.

The first group and the counters you slid in now fill the frame. That gives ten. The counters outside are the only ones left to add. You can check the move by putting the two parts of the second group back together.

*Lean.* moveBreak, fullFrame.
-/

theorem moveBreak (first fit rest : Nat) :
    first + (fit + rest) = (first + fit) + rest :=
  (Nat.add_assoc first fit rest).symm

theorem fullFrame (a b : Nat)
    (room : a ≤ 10) (enough : spaces a ≤ b) :
    spaces a + leftOut a b = b ∧
    a + spaces a = 10 ∧
    a + b = 10 + leftOut a b := by
  unfold leftOut
  unfold spaces at *
  omega

/-!
## When to stop

*Example 3.3.* You have seven counters inside and three outside. Is there a counter left over after filling the frame?

*Proof.* Seven needs three more to fill all ten boxes. Move the three inside. They fit exactly. There are zero left outside. So $`7+3=10` and $`10+0=10`. You can stop at ten.

*Lean.* exactFit, sevenAndThree.
-/

theorem exactFit (a : Nat) (room : a ≤ 10) :
    a + spaces a = 10 ∧
    leftOut a (spaces a) = 0 := by
  unfold leftOut spaces
  omega

theorem sevenAndThree :
    spaces 7 = 3 ∧ leftOut 7 3 = 0 ∧
    7 + 3 = 10 ∧ 10 + 0 = 10 := by
  decide

/-!
*Example 3.4.* The frame has six counters. There are three more on the table. Can you use the full-frame trick?

*Proof.* There are four spaces but only three counters to move. Fill three spaces. One box is still empty. Count on from six. Say “seven, eight, nine.” So $`6+3=9`. Stop there. An empty box is a place for a counter, and it does not count as one.

*Lean.* stillShort, sixAndThree.
-/

theorem stillShort (a b : Nat)
    (short : b < spaces a) : a + b < 10 := by
  unfold spaces at short
  omega

theorem sixAndThree :
    spaces 6 = 4 ∧ 3 < spaces 6 ∧
    spaces (6 + 3) = 1 ∧
    landings 6 3 = [7,8,9] ∧ 6 + 3 = 9 := by
  decide

/-!
## Play the hiding game

Play with a partner. One person fills part of the frame and puts a small pile beside it. The other person closes their eyes. Slide counters from the pile into the frame until you run out of room or run out of counters. Hide any counters left outside under your hand.

Ask your partner to open their eyes. Have them tell the story of the move. How many spaces were there? Which counters moved? What might still be under your hand? Lift your hand to check, then trade jobs. Try a round where the frame starts full.

*Figure 3. A frame with two open places.*

Which yellow counters will go inside? Cover the frame once it is full. Count what stays outside.

## Exercises

*Exercise 3.1.* Fill a frame with nine counters. Keep seven more beside it. Show how to add $`9+7` by moving just one counter.

*Hint.* Look for the last empty box in the bottom row.

*Solution 3.1.* Slide one counter into that box. The seven split into one and six. The nine and the one make ten. The other six stay outside. Read the picture as $`10+6=16`. So $`9+7=16`.

*Lean.* nineAndSeven.
-/

theorem nineAndSeven :
    spaces 9 = 1 ∧ 1 + 6 = 7 ∧ 9 + 1 = 10 ∧
    leftOut 9 7 = 6 ∧ 10 + 6 = 16 ∧
    9 + 7 = 16 := by
  decide

/-!
*Exercise 3.2.* Nora starts with $`7+6`. She moves three of the six into the frame. Then she writes $`10+6=16`. Which counters did she count twice?

*Hint.* Put a star on each counter you move. Find the stars before you add the outside group.

*Solution 3.2.* The three stars are already inside the ten. Nora used them again in the six. Only three of the six are outside. Use $`10+3=13` for the right total. Sixteen is three too many.

*Lean.* countedTwice.
-/

theorem countedTwice :
    7 + 3 = 10 ∧ 3 + 3 = 6 ∧
    leftOut 7 6 = 3 ∧ 7 + 6 = 13 ∧
    10 + 3 = 13 ∧ 10 + 6 = 16 ∧
    13 + 3 = 16 := by
  decide

/-!
*Exercise 3.3.* I started with eight counters in the frame. I filled it using counters from a bag. Four counters are still in the bag. How many were in the bag at the start?

*Hint.* Find the counters that came out of the bag. Put them back in your mind.

*Solution 3.3.* Eight had two spaces to fill. Two came out of the bag and four stayed in it. The bag started with $`2+4=6` counters. Check both pictures. Eight and six make fourteen. Ten and four also make fourteen.

*Lean.* bagPuzzle.
-/

theorem bagPuzzle :
    spaces 8 = 2 ∧ 2 + 4 = 6 ∧
    8 + 6 = 14 ∧ 10 + 4 = 14 ∧
    ∀ n, spaces 8 ≤ n → leftOut 8 n = 4 →
      n = 6 := by
  unfold leftOut spaces
  refine ⟨rfl, rfl, rfl, rfl, ?_⟩
  intro n h e
  omega

/-!
*Exercise 3.4.* A magician places some green counters in a ten-frame. You see nine yellow counters on the table. The magician covers the frame with a scarf and slides yellow counters under it, one into each empty box. “The frame is full!” Five yellow counters are still on the table.

Can you tell how many green counters are under the scarf? Can you tell the total number of counters, including the ones still on the table?

*Hint.* Make a row of nine paper dots. Put your hand over some dots until you can see just five. How many are under your hand?

*Solution 3.4.* Four are hidden because $`4+5=9`. Those four yellow counters went into the frame. Draw a full frame and color the last four boxes yellow. Five boxes in the top row and one below are green. That makes six green counters.

Check the trick two ways. The full frame and the five outside give $`10+5=15`. The six green and all nine yellow give $`6+9=15` too.

*Lean.* scarfClues, scarfCheck.
-/

theorem scarfClues (green yellow : Nat)
    (full : green + yellow = 10)
    (pile : yellow + 5 = 9) :
    yellow = 4 ∧ green = 6 := by
  omega

theorem scarfCheck :
    4 + 5 = 9 ∧ 5 + 1 = 6 ∧
    spaces 6 = 4 ∧ leftOut 6 9 = 5 ∧
    10 + 5 = 15 ∧ 6 + 9 = 15 := by
  decide

/-!
# 4. Doubles and their neighbors

Build a short train of red cubes. Make a blue train beside it. Match the first blue cube with the first red cube. Keep going until every red cube has a blue partner. Stop there. Run your finger down the two trains to check the pairs.

When we add a number to itself, we call the result a double. We can use the word as an instruction too. “Double six” asks you to put six with another six. Which doubles do you already know by heart?

## A partner for each cube

*Example 4.1.* Make a row of six red cubes. Put six blue cubes just below them. What is double six?

*Proof.* Touch a red cube and its blue partner together. Move along the rows, counting by twos. Say “two, four, six, eight, ten, twelve.” You touched six pairs. Double six is twelve. Write $`6+6=12`.

Try reading your picture another way. Cover the last pair with your hand. The five pairs you can see make ten cubes. Lift your hand. The last two bring you to twelve again.

*Lean.* oneMorePair, sixPairs.
-/

def twice (n : Nat) := n + n

def pairTotals : Nat → List Nat
  | 0 => []
  | n+1 => pairTotals n ++ [twice (n+1)]

theorem oneMorePair (n : Nat) :
    twice (n+1) = twice n + 2 := by
  unfold twice
  omega

theorem sixPairs :
    pairTotals 6 = [2,4,6,8,10,12] ∧
    twice 5 = 10 ∧ 10 + 2 = 12 ∧
    twice 6 = 12 ∧ 6 + 6 = 12 := by
  decide

/-!
*Example 4.2.* Keep the six red cubes. Put one more blue cube at the end of the blue train. Now there are seven blue cubes. Find $`6+7`.

*Proof.* Point to the blue cube without a red partner. Hide just that cube. You see six red and six blue, the double you just made. That is twelve. Show the extra blue cube. Twelve and one make thirteen, so $`6+7=13`.

What if you read the blue train first? The same extra cube sticks out. Seven and six make thirteen too.

*Lean.* extraBlue.
-/

theorem extraBlue :
    6 + 1 = 7 ∧ twice 6 = 12 ∧
    6 + 7 = twice 6 + 1 ∧
    12 + 1 = 13 ∧ 6 + 7 = 13 ∧
    7 + 6 = 13 := by
  decide

/-!
## One extra or one missing

*Theorem 4.3.* When one number is one more than the other, the total is one more than the smaller double. It is also one less than the larger double.

*Proof.* Line up the rows. Each cube in the shorter row has a partner, with one cube sticking out of the longer row. Cover that extra cube to see the smaller double. Uncover it to get one more.

Now put a spare cube in the empty place under the extra cube. You have made the larger double. Take the spare cube away again. The total you started with is one less than that double. You can use whichever double you remember more easily.

*Lean.* nearSmall, nearLarge.
-/

theorem nearSmall (n : Nat) :
    n + (n+1) = twice n + 1 ∧
    (n+1) + n = twice n + 1 := by
  unfold twice
  omega

theorem nearLarge (n : Nat) :
    n + (n+1) + 1 = twice (n+1) ∧
    (n+1) + n + 1 = twice (n+1) := by
  unfold twice
  omega

/-!
*Example 4.4.* Ada has five red cubes and seven blue cubes. Can she make two equal rows without adding a cube or taking one away?

*Proof.* The blue row has two cubes sticking out. Slide one of those cubes to the end of the red row. Leave its color alone. Count the rows now. The shorter row grew to six, and the longer row came down to six. Every cube is still on the table. So $`5+7=6+6=12`.

*Lean.* evenUp, adaRows.
-/

theorem evenUp (n : Nat) :
    n + (n+2) = twice (n+1) := by
  unfold twice
  omega

theorem adaRows :
    5 + 2 = 7 ∧ 5 + 1 = 6 ∧
    6 + 1 = 7 ∧ 5 + 7 = 6 + 6 ∧
    6 + 6 = 12 := by
  decide

/-!
Before you try the exercises, draw two rows of dots. Make the rows the same length, or give one row a single extra dot. Ask someone to point to a double in your picture. Can they show you a second way to find the total? Use a pencil cap for a spare dot so you can move it away again.

*Figure 4. A partner and a spare.*

Pair each red cube with a blue one. Point to the cube that has no partner.

## Exercises

*Exercise 4.1.* A toy spider has four legs on each side. A silly drawing of the spider has one extra leg on the right. How many legs are on the toy? How many are in the drawing?

*Hint.* Start with double four. Point to the leg that has no partner.

*Solution 4.1.* Four and four make eight legs on the toy. The drawing has four on one side and five on the other. Double four and one more make nine legs.

*Lean.* spider.
-/

theorem spider :
    twice 4 = 8 ∧ 4 + 1 = 5 ∧
    4 + 5 = twice 4 + 1 ∧ 4 + 5 = 9 := by
  decide

/-!
*Exercise 4.2.* Ben knows double eight is sixteen. Use his fact to find $`8+7`. Then check with double seven.

*Hint.* Imagine lending the row of seven a cube. Remember to ask for it back.

*Solution 4.2.* Eight and eight make sixteen. Take back the borrowed cube. There are fifteen left. To check, pair seven with seven. Those fourteen cubes and the extra one make fifteen too.

*Lean.* bensCheck.
-/

theorem bensCheck :
    twice 8 = 16 ∧ 8 + 7 + 1 = 16 ∧
    twice 7 = 14 ∧ 14 + 1 = 15 ∧
    8 + 7 = 15 := by
  decide

/-!
*Exercise 4.3.* Two trains have seventeen cubes altogether. The blue train has exactly one extra cube. How many cubes are in each train?

*Hint.* Set aside the extra cube. Look for the double that is left.

*Solution 4.3.* Sixteen cubes remain. Make eight pairs, with one cube for each train in each pair. The red train has eight. Put the extra cube back on the blue train to make nine. Check with $`8+9=17`.

*Lean.* mysteryTrains.
-/

theorem mysteryTrains :
    16 + 1 = 17 ∧ twice 8 = 16 ∧
    8 + 1 = 9 ∧ 8 + 9 = 17 ∧
    ∀ r b : Nat, r + b = 17 → b = r + 1 →
      r = 8 ∧ b = 9 := by
  refine ⟨rfl, rfl, rfl, rfl, ?_⟩
  intro r b total extra
  omega

/-!
*Exercise 4.4.* Four friends are making a picture with square tiles. They lay out four rows. From top to bottom, the rows have four, five, five and six tiles. You may move just one tile. Can you make all the rows the same length?

Use doubles to count the tiles after the move. Then check your total by using near doubles on the picture you started with.

*Hint.* Leave the two middle rows alone. Which row could lend a tile to the shortest row?

*Solution 4.4.* Slide the last tile of the bottom row up to the end of the top row. Four grows to five. Six comes down to five. Now each row has five tiles. Double five makes ten tiles in the top two rows. The bottom two rows have ten too. Double ten is twenty.

Go back to the first picture. Four and five make one less than ten. Five and six make one more than ten. Nine and eleven give twenty, just as before.

*Lean.* tileMove, countTiles.
-/

theorem tileMove (n : Nat) :
    n + (n+1) + (n+1) + (n+2) =
    twice (twice (n+1)) := by
  unfold twice
  omega

theorem countTiles :
    4 + 1 = 5 ∧ 5 + 1 = 6 ∧
    twice 5 = 10 ∧ twice 10 = 20 ∧
    4 + 5 = 9 ∧ 9 + 1 = 10 ∧
    5 + 6 = 11 ∧ 10 + 1 = 11 ∧
    9 + 11 = 20 := by
  decide

end S2.Join

/-!
# 5. How many ducks are left?
-/

namespace S2.Gap

/-!
## On the pond

Make a pond on the table with a piece of blue paper. Pick eight small toys to be your ducks. Put them all on the pond. Give one duck a name. Will that duck stay for a swim or go for a walk?

We will use the sign $`-` when we take something away. Read it as “minus.” When you tell the story out loud, you can say “take away.” Listen for three things. How many did you start with? How many went away? How many are still there?

*Example 5.1.* Eight toy ducks are on the pond. Three walk onto the grass. How many are still on the pond?

*Proof.* Move one duck at a time. After the first duck leaves, seven are swimming. After the second, six are swimming. After the third, five are swimming. Stop moving ducks now. Count only the ones on the blue paper.

$$`8-3=5`

Point to the eight in the number sentence. That was the whole group at the start. The three tells how many moved. The five tells how many stayed on the pond.

*Lean.* duckSteps, pondAnswer.
-/

theorem duckSteps :
    8 - 1 = 7 ∧
    7 - 1 = 6 ∧
    6 - 1 = 5 := by
  decide

theorem pondAnswer :
    3 ≤ 8 ∧ 8 - 3 = 5 := by
  decide

/-!
## Taking none or taking all

*Example 5.2.* Put six ducks on the pond. This time a bell rings and no ducks leave. Then a second bell rings and all six walk onto the grass. How many are swimming after each bell?

*Proof.* At the first bell keep your hands still. Count the six ducks on the pond. At the second bell move every duck to the grass. Run your finger over the empty pond. You have no ducks left to count.

$$`6-0=6`

$$`6-6=0`

The first zero tells how many left the pond. The last zero tells how many stayed on it.

*Lean.* twoBells.
-/

theorem twoBells :
    6 - 0 = 6 ∧ 6 - 6 = 0 := by
  decide

/-!
*Theorem 5.3.* Start with any group. Taking away none leaves the whole group. Taking away the whole group leaves zero. Both rules work even if you start with an empty group.

*Proof.* Imagine giving each toy on the pond a spot. If you move none, every toy still has its spot. If you move all the toys, every spot is empty. With an empty pond there is nothing to move in either game. In that case $`0-0=0`.

*Lean.* takeNone, takeAll, emptyPond.
-/

theorem takeNone (start : Nat) :
    start - 0 = start := by
  omega

theorem takeAll (start : Nat) :
    start - start = 0 := by
  omega

theorem emptyPond : 0 - 0 = 0 := by
  decide

/-!
## Put them back to check

*Theorem 5.4.* If you take away only toys you have, putting back the ones you took away gives the starting number again.

*Proof.* Keep the toys that stayed in one group. Keep all the toys that moved in a second group. Each starting toy belongs to just one group. Push the groups together. You now have every starting toy once. For the first pond story the check is $`5+3=8`.

*Lean.* putBack, pondCheck.
-/

theorem putBack (start moved : Nat)
    (enough : moved ≤ start) :
    start - moved + moved = start := by
  omega

theorem pondCheck : 5 + 3 = 8 := by
  decide

/-!
*Figure 5. A swim and a walk.*

Count the ducks on the grass. Then find the ones that are still swimming. Which group does the question ask about?

## Exercises

*Exercise 5.1.* Draw nine stars. Put a ring around four stars to show the ones you give to a friend. How many do you keep? Write the take-away sentence and a check.

*Hint.* Touch each star outside the ring once.

*Solution 5.1.* Five stars are outside. You keep five, so $`9-4=5`. Push the two groups back together in your mind. Five kept and four given away account for all nine, since $`5+4=9`.

*Lean.* starCheck.
-/

theorem starCheck :
    4 ≤ 9 ∧ 9 - 4 = 5 ∧ 5 + 4 = 9 := by
  decide

/-!
*Exercise 5.2.* Leo starts with seven toy cars. He parks two in a garage. He writes $`7-2=2` for the cars still on the road. Which number did he count? Help him fix his answer.

*Hint.* Try putting his answer together with the two parked cars.

*Solution 5.2.* Leo counted the two parked cars. His check gives $`2+2=4`, which misses some cars. Count the cars on the road instead. There are five. Write $`7-2=5` and check $`5+2=7`.

*Lean.* parkedCars.
-/

theorem parkedCars :
    2 + 2 = 4 ∧ 4 ≠ 7 ∧
    7 - 2 = 5 ∧ 5 + 2 = 7 := by
  decide

/-!
*Exercise 5.3.* A box holds ten crayons. In one story ten stay in the box. In another story none stay. How many come out in each story? Can any other answer work?

*Hint.* Put the crayons that came out back with the ones that stayed.

*Solution 5.3.* With ten still inside, taking out zero is the only way to start and end with ten. With zero inside, all ten must have come out. The checks are $`10+0=10` and $`0+10=10`. The first story gives $`10-0=10`. The second gives $`10-10=0`.

*Lean.* crayonStories, onlyChoices.
-/

theorem crayonStories :
    10 + 0 = 10 ∧ 0 + 10 = 10 ∧
    10 - 0 = 10 ∧ 10 - 10 = 0 := by
  decide

theorem onlyChoices (out : Nat)
    (enough : out ≤ 10) :
    (10 - out = 10 ↔ out = 0) ∧
    (10 - out = 0 ↔ out = 10) := by
  omega

/-!
*Exercise 5.4.* The captain of a little ferry has mixed up three notes. One says “3 people,” one says “5 people” and one says “8 people.” One note tells how many got off at Pine Island. Another tells how many got off at Shell Island. The last one tells how many got off during the whole trip.

Twelve people rode the ferry at the start. Nine were still riding after Pine Island. Four were still riding after Shell Island. Nobody got on along the way. Can you put the notes in the right places?

*Hint.* Draw twelve seats. Cross out just enough people to leave nine. Use a different color when you reach the next island.

*Solution 5.4.* At Pine Island, three people got off because $`12-3=9`. Put the 3 note there. Now start with the nine still riding. At Shell Island, five got off because $`9-5=4`. Put the 5 note there.

Count both colors of crosses. There are $`3+5=8` crosses. The 8 note belongs to the whole trip. Check by taking eight from the starting crowd. The answer is $`12-8=4`, just the people still aboard.

*Lean.* ferryCheck, ferryNotes.
-/

theorem ferryCheck :
    12 - 3 = 9 ∧ 9 - 5 = 4 ∧
    3 + 5 = 8 ∧ 12 - 8 = 4 := by
  decide

theorem ferryNotes (pine shell : Nat)
    (aboard : pine ≤ 12 ∧ shell ≤ 9)
    (first : 12 - pine = 9)
    (second : 9 - shell = 4) :
    pine = 3 ∧ shell = 5 ∧ pine + shell = 8 := by
  omega

/-!
# 6. The beads in the bag

## Find the missing part

Mia is making a bracelet. She tips some beads out of a bag and keeps the rest hidden. You can use buttons and a cup to play her game. Ask a friend to hide some buttons. Make sure you know how many there were before any went under the cup.

An addend is one of the numbers we put together when we add. A missing addend is a part we still have to find. You can leave a little space for it on your paper.

*Example 6.1.* Mia has nine beads in all. Four red beads are on the table. The rest are blue and still in the bag. How many blue beads are hidden?

*Proof.* Put down four buttons for the red beads. Add buttons one by one until you have nine. As you put down the new buttons, say “five, six, seven, eight, nine.” Count the new buttons alone. There are five. Fill the space after the plus sign with five.

$$`4+5=9`

You can also start with all nine and slide the four red ones away. The five blue beads are the part left over.

$$`9-4=5`

*Lean.* beadCount, hiddenBlue.
-/

theorem beadCount :
    4 + 1 = 5 ∧ 5 + 1 = 6 ∧
    6 + 1 = 7 ∧ 7 + 1 = 8 ∧
    8 + 1 = 9 := by
  decide

theorem hiddenBlue :
    4 + 5 = 9 ∧ 9 - 4 = 5 := by
  decide

/-!
## A family of number sentences

*Example 6.2.* Use the two colors of beads to tell four things about the same bracelet.

*Proof.* Count red first and then blue. Now start over and count blue first. You get the same nine beads each way.

$$`4+5=9\qquad 5+4=9`

Cover the four red beads and you see five blue ones. Cover the five blue beads instead and you see four red ones.

$$`9-4=5\qquad 9-5=4`

These sentences make a fact family. On the adding lines, the two parts take turns going first. On the take-away lines, the whole goes first both times.

*Lean.* beadFamily.
-/

theorem beadFamily :
    4 + 5 = 9 ∧ 5 + 4 = 9 ∧
    9 - 4 = 5 ∧ 9 - 5 = 4 := by
  decide

/-!
*Theorem 6.3.* When two parts make a whole, taking away either part leaves the other. You can find a missing part even when it comes first in an adding sentence.

*Proof.* Put one group on each side of a piece of paper. Together they make the whole. Fold the paper so the first group is hidden. The second group is all you see. Open the paper and hide the second group instead. Only the first group shows. Neither group is bigger than the whole, so either take-away step is safe.

*Lean.* partsFit, familyRule.
-/

theorem partsFit (a b total : Nat)
    (together : a + b = total) :
    a ≤ total ∧ b ≤ total := by
  omega

theorem familyRule (a b total : Nat)
    (together : a + b = total) :
    b + a = total ∧
    total - a = b ∧ total - b = a := by
  omega

/-!
## Can two answers fit?

*Example 6.4.* A friend thinks the bag in Mia's game could hold six blue beads. Could five and six both work?

*Proof.* Try the friend's answer. Four and six make ten. Mia has only nine beads, so six does not fit. Five does fit. There is room for just one answer because taking four away from the whole leaves the same group of five every time.

*Lean.* sixTooMany, sameMissing.
-/

theorem sixTooMany : 4 + 6 = 10 ∧ 10 ≠ 9 := by
  decide

theorem sameMissing (seen a b whole : Nat)
    (first : seen + a = whole)
    (second : seen + b = whole) :
    a = b := by
  omega

/-!
*Figure 6. Beads behind the cloth.*

Use a scrap of paper to hide the part inside the bag. Point to the part you can see and name the whole.

## Exercises

*Exercise 6.1.* A button trail ends with three gold buttons. There are eight buttons in all. How many come before the gold ones? Put your answer first in an adding sentence.

*Hint.* Draw eight dots and cover the last three.

*Solution 6.1.* The five uncovered dots come first. Write $`8-3=5`. Now follow the trail in order. Five buttons and then three gold ones give $`5+3=8`.

*Lean.* buttonTrail.
-/

theorem buttonTrail :
    8 - 3 = 5 ∧ 5 + 3 = 8 := by
  decide

/-!
*Exercise 6.2.* Six spots are on one wing of a ladybug and six on the other. Make the fact family. How many different sentences do you see?

*Hint.* Try swapping the two parts. Look closely at what you wrote.

*Solution 6.2.* There are twelve spots because $`6+6=12`. Swapping the sixes gives the very same line. Cover either wing and you get $`12-6=6` both times. Only two different sentences appear, one for adding and one for taking away.

*Lean.* twinWings, equalParts.
-/

theorem twinWings :
    6 + 6 = 12 ∧ 12 - 6 = 6 := by
  decide

theorem equalParts (a : Nat) :
    a + a - a = a := by
  omega

/-!
*Exercise 6.3.* A bag and the table together hold eleven beads. All eleven are on the table. What belongs in the space before “plus eleven makes eleven”? Explain how you know.

*Hint.* Think about what is in the bag when every bead is out.

*Solution 6.3.* The whole is eleven. Take away the eleven you see. That gives $`11-11=0`, so the bag is empty. The missing first number is zero. Check with $`0+11=11`. Any extra bead would make the total too big.

*Lean.* emptyBag, noExtra.
-/

theorem emptyBag :
    11 - 11 = 0 ∧ 0 + 11 = 11 := by
  decide

theorem noExtra (extra : Nat)
    (someBeads : 0 < extra) :
    11 < extra + 11 := by
  omega

/-!
*Exercise 6.4.* Draw a sun, a moon and a star. Each picture hides a number. The same picture always hides the same number.

Two suns together make twelve. A sun and a moon together make fifteen. A moon and a star together make thirteen. What do a star and a sun make together? Try to solve the puzzle before you write any numbers on your pictures.

*Hint.* Make two matching piles of counters for the suns. When you know one picture, use it to uncover the next one.

*Solution 6.4.* Share twelve counters between the suns, giving one to each in turn. Each sun gets six. Check $`6+6=12`.

Now uncover the moon. The sun takes six of the fifteen, so the moon gets $`15-6=9`. The moon takes nine of the thirteen in the last clue. That leaves $`13-9=4` for the star.

Read your pictures back. Six and nine make fifteen. Nine and four make thirteen. All the clues fit. Put the star beside the sun. Their secret total is $`4+6=10`.

*Lean.* skyCheck, skyClues.
-/

theorem skyCheck :
    6 + 6 = 12 ∧ 15 - 6 = 9 ∧ 13 - 9 = 4 ∧
    6 + 9 = 15 ∧ 9 + 4 = 13 ∧ 4 + 6 = 10 := by
  decide

theorem skyClues (sun moon star : Nat)
    (a : sun + sun = 12)
    (b : sun + moon = 15)
    (c : moon + star = 13) :
    sun = 6 ∧ moon = 9 ∧ star = 4 ∧
    star + sun = 10 := by
  omega

/-!
# 7. How many more?

## Line up the blocks

Build a road of yellow blocks and a road of green blocks. Use blocks of the same size. Start both roads at the same line. Leave no spaces between blocks. Now you can point to one yellow block and the green block beside it.

This is a comparing game. Nobody takes a block away. We want to know how many blocks in the longer road have no partner. We call that number the gap.

*Example 7.1.* The yellow road has seven blocks. The green road has eleven. How many more green blocks are there?

*Proof.* Match the first green block with the first yellow one. Keep matching along the rows. Stop when every yellow block has a partner. Seven green blocks are paired. Four green blocks stick out past the end.

$$`11-7=4`

Try putting four more blocks on the yellow road. The two roads now end at the same place, since $`7+4=11`.

*Lean.* blockRoads.
-/

theorem blockRoads :
    7 ≤ 11 ∧ 11 - 7 = 4 ∧ 7 + 4 = 11 := by
  decide

/-!
## Count the jumps

*Example 7.2.* Close your eyes and picture the same roads. Can you find the gap by counting up from seven?

*Proof.* Put a finger on seven on a number track. Say “eight” and make one jump. Say “nine” for the next jump. Then say “ten” and “eleven.” Hold up one finger on your other hand for each jump.

$$`7+1=8\qquad 8+1=9`

$$`9+1=10\qquad 10+1=11`

You made four jumps. Seven was where you started. If you had held up a finger for seven too, you would have counted five numbers instead of four jumps.

*Lean.* jumpStops, jumpCount.
-/

theorem jumpStops :
    7 + 1 = 8 ∧ 8 + 1 = 9 ∧
    9 + 1 = 10 ∧ 10 + 1 = 11 := by
  decide

theorem jumpCount :
    7 + 4 = 11 ∧ 4 + 1 = 5 ∧ 7 + 5 ≠ 11 := by
  decide

/-!
*Theorem 7.3.* Count up from the smaller number to the bigger one in jumps of one. The number of jumps is the bigger number minus the smaller one.

*Proof.* Think of adding one block to the short road for each jump. Once you reach the other end, the starting blocks and the new blocks together make the longer road. Take the starting part out of that whole. The new blocks are left. Each stands for one jump. This gives the same gap you found by pairing.

*Lean.* jumpsFillGap, gapFillsRoad.
-/

theorem jumpsFillGap (small big jumps : Nat)
    (finish : small + jumps = big) :
    small ≤ big ∧ big - small = jumps := by
  omega

theorem gapFillsRoad (small big : Nat)
    (order : small ≤ big) :
    small + (big - small) = big := by
  omega

/-!
## More and fewer

*Example 7.4.* Sam has thirteen stamps. Lena has nine. How many more stamps does Sam have? How many fewer does Lena have?

*Proof.* Start at nine. Jump to ten, eleven, twelve and thirteen. There are four jumps. Sam has four more because $`9+4=13`. Lena has four fewer because $`13-4=9`. Both questions ask about the same gap. The number sentence for finding it is $`13-9=4`.

*Lean.* stamps, twoQuestions.
-/

theorem stamps :
    9 + 4 = 13 ∧ 13 - 4 = 9 ∧
    13 - 9 = 4 := by
  decide

theorem twoQuestions (small big gap : Nat)
    (filled : small + gap = big) :
    gap ≤ big ∧ big - gap = small ∧
    big - small = gap := by
  omega

/-!
*Figure 7. Two rows starting together.*

Look down each column. Run a finger under the green blocks with no yellow partner.

## Exercises

*Exercise 7.1.* Two friends each collect eight shells. How many more shells does either friend have? Show the answer on a number track.

*Hint.* Find your starting place and your stopping place before you move.

*Solution 7.1.* Start on eight. The other collection has eight too, so you are already at the stopping place. You need zero jumps. Neither friend has more. The check is $`8-8=0`.

*Lean.* shellTie, noJumps.
-/

theorem shellTie : 8 - 8 = 0 ∧ 8 + 0 = 8 := by
  decide

theorem noJumps (start jumps : Nat)
    (same : start + jumps = start) :
    jumps = 0 := by
  omega

/-!
*Exercise 7.2.* Ana counts from sixteen to twenty. She says “sixteen, seventeen, eighteen, nineteen, twenty” and reports a gap of five. Mark the jumps and fix her answer.

*Hint.* Put a dot at sixteen. Draw the first jump only when you say seventeen.

*Solution 7.2.* The jumps land on seventeen, eighteen, nineteen and twenty. The dot at sixteen marks the start. The gap is four. Check $`16+4=20`. Five jumps would land on twenty-one.

*Lean.* anaStops, anaCheck.
-/

theorem anaStops :
    16 + 1 = 17 ∧ 17 + 1 = 18 ∧
    18 + 1 = 19 ∧ 19 + 1 = 20 := by
  decide

theorem anaCheck :
    20 - 16 = 4 ∧ 16 + 4 = 20 ∧
    16 + 5 = 21 := by
  decide

/-!
*Exercise 7.3.* Go back to the yellow and green roads. Give each road two more blocks. Which road is longer now? Does the gap change? Tell a friend why.

*Hint.* Make pairs with the new blocks before you put them down.

*Solution 7.3.* The yellow road grows to nine blocks and the green road grows to thirteen. Green is still longer. The new blocks make two pairs. They add no extra blocks without partners. The gap stays four because $`13-9=4`. Adding the same number to both rows keeps the gap.

*Lean.* longerRoads, sameGap.
-/

theorem longerRoads :
    7 + 2 = 9 ∧ 11 + 2 = 13 ∧
    9 < 13 ∧ 13 - 9 = 4 := by
  decide

theorem sameGap (small big extra : Nat)
    (order : small ≤ big) :
    small + extra ≤ big + extra ∧
    (big + extra) - (small + extra) =
      big - small := by
  omega

/-!
*Exercise 7.4.* Two pirates want the same number of coins in each chest. The big chest holds sixteen coins. The little chest holds eight. A parrot calls out, “The gap is eight! Move eight!”

Move one coin at a time from the big chest to the little chest. When should you stop? What would happen if you followed the parrot's plan?

*Hint.* Make two piles of buttons. After each move, count both piles. Watch what happens to the gap when one pile shrinks and the other grows.

*Solution 7.4.* At first the gap is $`16-8=8`. Move one coin. Now the piles have fifteen and nine. Count up from nine to fifteen. The gap is six. One move closed two spaces!

After two moves the counts are fourteen and ten, a gap of four. After three they are thirteen and eleven, a gap of two. After four each chest has twelve. Stop there.

The parrot's eight moves would leave $`16-8=8` coins in the big chest and $`8+8=16` in the little one. The chests would have traded places in the game!

*Lean.* chestGaps, parrotPlan, equalChests.
-/

theorem chestGaps :
    16 - 8 = 8 ∧
    16 - 1 = 15 ∧ 8 + 1 = 9 ∧ 15 - 9 = 6 ∧
    16 - 2 = 14 ∧ 8 + 2 = 10 ∧ 14 - 10 = 4 ∧
    16 - 3 = 13 ∧ 8 + 3 = 11 ∧ 13 - 11 = 2 ∧
    16 - 4 = 12 ∧ 8 + 4 = 12 := by
  decide

theorem parrotPlan :
    16 - 8 = 8 ∧ 8 + 8 = 16 ∧ 16 ≠ 8 := by
  decide

theorem equalChests (moves : Nat)
    (enough : moves ≤ 16) :
    16 - moves = 8 + moves ↔ moves = 4 := by
  omega

/-!
# 8. A stop at ten

## Two jumps back

Draw a number track from zero to twenty. Make the mark at ten stand out with a bright color. Pick a tiny toy to hop along the track. Let its feet show which number you are on.

When you subtract, you can move back one space at a time. You can also make longer jumps. Try saying how far you plan to jump before you move the toy.

*Example 8.1.* Start at fourteen and go back six spaces. Can you stop at ten on the way?

*Proof.* Look at the spaces from fourteen back to ten. There are four. Make one jump of four to land on ten.

$$`14-4=10`

You planned to go back six spaces. You used four, so you still owe two spaces. Jump back two from ten.

$$`6-4=2\qquad 10-2=8`

The two jumps cover $`4+2=6` spaces. The toy lands on eight. Now you can write $`14-6=8`.

*Lean.* trackPlan, trackLanding.
-/

theorem trackPlan :
    14 - 4 = 10 ∧ 6 - 4 = 2 ∧
    4 + 2 = 6 := by
  decide

theorem trackLanding :
    10 - 2 = 8 ∧ 14 - 6 = 8 := by
  decide

/-!
## Keep track of what is left to do

*Example 8.2.* You have sixteen grapes. You want to eat nine. You eat six first. How many grapes are left in the bowl? How many more do you plan to eat?

*Proof.* After the first snack the bowl holds ten because $`16-6=10`. Your plan was to eat nine. You have already eaten six. That leaves $`9-6=3` more to eat. These are two different counts. Ten tells what is in the bowl. Three tells what is left of your plan.

Eat those three. The bowl now holds $`10-3=7`. You ate nine grapes in all, since $`6+3=9`. So $`16-9=7`.

*Lean.* snackPlan, snackFinish.
-/

theorem snackPlan :
    16 - 6 = 10 ∧ 9 - 6 = 3 := by
  decide

theorem snackFinish :
    10 - 3 = 7 ∧ 6 + 3 = 9 ∧
    16 - 9 = 7 := by
  decide

/-!
*Theorem 8.3.* If you have enough to take away both parts, taking them away one at a time leaves the same amount as taking them away together.

*Proof.* Make a row of counters. Slide the first part to the left. Now slide the second part over beside it. Count the counters you moved. You moved just the two parts together. The counters still in place are exactly the ones that would stay if you slid both parts away in one go.

*Lean.* bothFit, twoStages.
-/

theorem bothFit (start first next : Nat)
    (enough : first + next ≤ start) :
    first ≤ start ∧ next ≤ start - first := by
  omega

theorem twoStages (start first next : Nat)
    (enough : first + next ≤ start) :
    next ≤ start - first ∧
    (start - first) - next =
      start - (first + next) := by
  exact ⟨(bothFit _ _ _ enough).2, by omega⟩

/-!
## When to stop

*Example 8.4.* Finn wants to work out $`17-5`. Should he jump all the way back to ten first?

*Proof.* It takes seven spaces to go from seventeen back to ten. Finn only needs to move five. Seven is too many. He can go back two to fifteen and three more to twelve. His two jumps add to five. The answer is $`17-5=12`.

*Lean.* shorterPlan.
-/

theorem shorterPlan :
    17 - 10 = 7 ∧ 5 < 7 ∧
    17 - 2 = 15 ∧ 15 - 3 = 12 ∧
    2 + 3 = 5 ∧ 17 - 5 = 12 := by
  decide

/-!
*Figure 8. A rest on the way back.*

Trace the jumps from right to left. Touch ten as you pass it. Count the spaces in each jump.

## Exercises

*Exercise 8.1.* Start your toy on thirteen. Move back eight spaces with a stop at ten. How long is each jump? Where do you land?

*Hint.* Say how far it is from thirteen to ten. Take that many spaces out of your plan of eight.

*Solution 8.1.* The first jump is three because $`13-3=10`. You still have $`8-3=5` spaces to go. Jump back five to land on five. Together the jumps give $`13-8=5`.

*Lean.* fromThirteen.
-/

theorem fromThirteen :
    13 - 3 = 10 ∧ 8 - 3 = 5 ∧
    10 - 5 = 5 ∧ 13 - 8 = 5 := by
  decide

/-!
*Exercise 8.2.* Noor starts on twelve. She wants to go back seven. She jumps back two to ten and then back seven again. What did she do? Fix her second jump.

*Hint.* Count both jumps, even the one she used to reach ten.

*Solution 8.2.* Noor went back $`2+7=9` spaces and landed on three. She used two of her seven spaces on the first jump. She needs only $`7-2=5` more. From ten she should land on five. Check $`12-7=5`.

*Lean.* extraJump, fixedJump.
-/

theorem extraJump :
    12 - 2 = 10 ∧ 2 + 7 = 9 ∧
    10 - 7 = 3 ∧ 12 - 9 = 3 := by
  decide

theorem fixedJump :
    7 - 2 = 5 ∧ 10 - 5 = 5 ∧
    12 - 7 = 5 := by
  decide

/-!
*Exercise 8.3.* Make two plans for $`15-8`. In one, stop at ten. In the other, take two jumps of the same size. Do they land together?

*Hint.* Find two equal groups that make eight. Keep the starting place the same for both plans.

*Solution 8.3.* Jump back five to ten and then three to seven. That uses $`5+3=8` spaces. For the other plan use $`4+4=8`. Jump back four from fifteen to eleven and four more from eleven to seven. Both toys land on seven, so $`15-8=7`.

*Lean.* stopAtTen, equalJumps.
-/

theorem stopAtTen :
    15 - 5 = 10 ∧ 10 - 3 = 7 ∧
    5 + 3 = 8 ∧ 15 - 8 = 7 := by
  decide

theorem equalJumps :
    4 + 4 = 8 ∧ 15 - 4 = 11 ∧
    11 - 4 = 7 := by
  decide

/-!
*Exercise 8.4.* A frog starts on stone seventeen. It has three jump cards. One says “back 2,” one says “back 3” and one says “back 5.” The frog must use each card once. It wants to land on stone ten for a drink and finish on stone seven.

Find two orders for the cards that work. Could there be a third?

*Hint.* How far back is the drinking stone? Which two cards cover that many spaces together?

*Solution 8.4.* The frog needs to go back $`17-10=7` spaces to get a drink. No single card says seven. All three take it back $`2+3+5=10` spaces, too far for the drink. So the frog must drink after two jumps.

Two and three make five. Three and five make eight. Only two and five make seven. Try the two first. The frog lands on fifteen, then ten, then seven. Try the five first. It lands on twelve, then ten, then seven. Both times the last jump is three. Those are the only two orders that work.

*Lean.* frogPairs, frogRoutes, frogChoices.
-/

theorem frogPairs :
    17 - 10 = 7 ∧ 2 + 3 + 5 = 10 ∧
    2 + 3 = 5 ∧ 3 + 5 = 8 ∧ 2 + 5 = 7 := by
  decide

theorem frogRoutes :
    17 - 2 = 15 ∧ 15 - 5 = 10 ∧
    17 - 5 = 12 ∧ 12 - 2 = 10 ∧
    10 - 3 = 7 := by
  decide

theorem frogChoices (a b c : Nat)
    (cards : [a,b,c].Perm [2,3,5]) :
    (17 - a = 10 ∨ 17 - a - b = 10 ∨
      17 - a - b - c = 10) ↔
    (a = 2 ∧ b = 5 ∧ c = 3) ∨
    (a = 5 ∧ b = 2 ∧ c = 3) := by
  have h2 := cards.mem_iff.mpr
    (show 2 ∈ [2,3,5] by decide)
  have h3 := cards.mem_iff.mpr
    (show 3 ∈ [2,3,5] by decide)
  have h5 := cards.mem_iff.mpr
    (show 5 ∈ [2,3,5] by decide)
  simp only [List.mem_cons, List.not_mem_nil,
    or_false] at h2 h3 h5
  omega

end S2.Gap

/-!
# 9. Packets of ten
-/

namespace S2.Trade

/-!
Imagine you are in charge of the pencil shelf. Each full packet holds ten pencils. A cup holds the loose pencils. When a class asks for pencils, you can give them full packets or reach into the cup.

Can you count what is on the shelf without opening a packet? Try tapping the desk once for each packet. Say the number of pencils so far as you tap. When you get to the cup, switch to counting one at a time.

## More packets arrive

*Example 9.1.* You have three full packets and four loose pencils. Two more full packets arrive. You now have $`54` pencils.

*Proof.* Tap three times and say “ten, twenty, thirty.” Count the four loose pencils next. You started with $`34`.

The two new packets bring $`20` pencils. Put them next to the first three. Now tap once for each packet and say “ten, twenty, thirty, forty, fifty.” The cup still holds four. Count on from fifty to fifty-four.

$$`34+20=54`

Look at the last digit in each of the numbers $`34` and $`54`. The four tells you how many pencils are in the cup.

*Lean.* pencilDelivery.
-/

def count (tens ones : Nat) : Nat :=
  10 * tens + ones

theorem pencilDelivery :
    count 3 4 = 34 ∧ count 2 0 = 20 ∧
    count (3+2) 4 = 54 ∧ 34 + 20 = 54 := by
  decide

/-!
*Theorem 9.2.* When you add whole packets of ten, you can add the packet counts and keep the same loose pencils.

*Proof.* Set the old packets on one side of the desk and the new packets on the other. Each packet adds ten to the count. Counting all the packets together gives the same number of pencils as counting the old packets and then the new ones. Add the pencils in the cup just once. Nothing went into the cup or came out of it.

*Lean.* addPackets.
-/

theorem addPackets (old loose more : Nat) :
    count old loose + 10 * more =
      count (old + more) loose := by
  unfold count
  omega

/-!
## Give some packets away

*Example 9.3.* The shelf holds $`67` pencils in six packets and a cup. The art room takes four full packets. There are $`27` pencils left.

*Proof.* Four full packets hold forty pencils. Take four packets from six. Two packets are left. The seven loose pencils stay in the cup. Two tens and seven ones make twenty-seven.

$$`67-40=27`

Check by putting the four packets back. You get six packets again, with the same seven pencils in the cup.

*Lean.* artRoom.
-/

theorem artRoom :
    count 6 7 = 67 ∧ 6 - 4 = 2 ∧
    count 2 7 = 27 ∧ 67 - 40 = 27 ∧
    27 + 40 = 67 := by
  decide

/-!
*Theorem 9.4.* If you have enough packets, take away whole tens by taking away that many packets. Keep the loose count.

*Proof.* Move the packets you are giving away to a second shelf. Count the packets still on the first shelf and add its loose pencils. To check, put the moved packets back. They add exactly the tens you took away. This brings the first shelf back to the starting count.

*Lean.* takePackets.
-/

theorem takePackets (old loose gone : Nat)
    (enough : gone ≤ old) :
    count old loose - 10 * gone =
      count (old - gone) loose ∧
    count (old - gone) loose + 10 * gone =
      count old loose := by
  unfold count
  omega

/-!
*Figure 9. Pencils by the packet.*

Point to the packets that just arrived. Where are the four pencils you count one at a time?

## Exercises

*Exercise 9.1.* A box has $`26` pencils. Add three full packets. Then give one full packet to a friend. How many pencils are in the box after each move?

*Hint.* Draw a long line for a packet and a dot for a loose pencil. Which marks should you cross out?

*Solution 9.1.* Start with two lines and six dots. Add three lines. Five lines and six dots mean $`56` pencils. Cross out one line. Four lines and six dots mean $`46` pencils. The moves were $`26+30=56` and $`56-10=46`.

*Lean.* boxMoves.
-/

theorem boxMoves :
    count 2 6 = 26 ∧ count 5 6 = 56 ∧
    count 4 6 = 46 ∧ 26 + 30 = 56 ∧
    56 - 10 = 46 := by
  decide

/-!
*Exercise 9.2.* The shelf had $`18` pencils. A delivery of full packets brought the count to $`68`. How many packets came?

*Hint.* Count up by tens. Hold up one finger for each jump.

*Solution 9.2.* Say $`28,38,48,58,68`. You made five jumps. That is five packets, or fifty pencils. Check with $`18+50=68`. You can also compare the one packet at the start with the six packets at the end.

*Lean.* missingDelivery.
-/

theorem missingDelivery :
    [18+10,28+10,38+10,48+10,58+10] =
      [28,38,48,58,68] ∧
    18 + 50 = 68 ∧
    ∀ n : Nat, 18 + 10*n = 68 → n = 5 := by
  refine ⟨by decide,by decide,?_⟩
  intro n h
  omega

/-!
*Exercise 9.3.* Sam says $`43-30=10`. What did Sam forget? Give the right answer and check it.

*Hint.* Imagine the cup on the shelf.

*Solution 9.3.* Sam counted the one packet left after taking three packets from four. That packet holds ten pencils. The cup still has three more. The answer is $`13`. Putting the thirty back gives $`13+30=43`. Starting at Sam's ten and putting thirty back would give only forty.

*Lean.* forgottenCup.
-/

theorem forgottenCup :
    4 - 3 = 1 ∧ count 1 3 = 13 ∧
    43 - 30 = 13 ∧ 13 + 30 = 43 ∧
    10 + 30 = 40 ∧ 40 ≠ 43 := by
  decide

/-!
*Exercise 9.4.* The fox class has $`76` pencils and the owl class has $`16`. Each class has six loose pencils in a cup. All the others are in packets of ten. The foxes want to share until both classes have the same number. They can pass only full packets to the owls. How many packets should they pass? How will you know when to stop?

*Hint.* Draw two shelves. Each time a packet leaves one shelf, put it on the other. Read both counts aloud.

*Solution 9.4.* The foxes have seven packets. The owls have one. Leave the cups alone.

Pass one packet. Now the foxes have $`66` pencils and the owls have $`26`. Pass another. The counts are $`56` and $`36`. Pass a third. Both classes now have four packets and six loose pencils. That makes $`46` each.

Stop at three packets. A fourth would leave the foxes with $`36` and give the owls $`56`. The owls would have more, and passing even more packets their way could only make that gap bigger.

*Lean.* foxShelves, sharePackets.
-/

theorem foxShelves :
    count 7 6 = 76 ∧ count 1 6 = 16 ∧
    (76-10,16+10) = (66,26) ∧
    (76-20,16+20) = (56,36) ∧
    (76-30,16+30) = (46,46) ∧
    count 4 6 = 46 ∧
    (76-40,16+40) = (36,56) := by
  decide +kernel

theorem sharePackets (n : Nat) (h : n ≤ 7) :
    (76-10*n = 16+10*n ↔ n = 3) ∧
    (4 ≤ n → 76-10*n < 16+10*n) := by
  omega

/-!
# 10. Build a ten as you add

Find some cubes that snap together, or draw little squares on paper. We will call a row of ten cubes a ten-stick. Keep a space for sticks on the left of your desk. Leave room for loose cubes on the right.

You and a friend have each built a number. Slide the two sets together. Are there enough loose cubes to build a new stick? Look before you count.

## When the loose cubes fit

*Example 10.1.* Add $`32` and $`24`. Together they make $`56`.

*Proof.* Build $`32` with three sticks and two loose cubes. Build $`24` with two sticks and four loose cubes. Start on the right. Two loose cubes and four loose cubes make six. You can leave all six loose.

Now look on the left. Three sticks and two sticks make five sticks. Put the two counts together. Five tens and six ones make $`56`.

$$`32+24=56`

*Lean.* sixLoose.
-/

theorem sixLoose :
    count 3 2 = 32 ∧ count 2 4 = 24 ∧
    2 + 4 = 6 ∧ 6 < 10 ∧ 3 + 2 = 5 ∧
    count 5 6 = 56 ∧ 32 + 24 = 56 := by
  decide

/-!
## When a new stick is ready

*Example 10.2.* Add $`28` and $`15`. This time the loose cubes make a new stick. The sum is $`43`.

*Proof.* Set out two sticks and eight loose cubes. Put one stick and five more loose cubes beside them. The loose cubes give $`8+5=13`.

Slide two of the five next to the eight. Snap those ten together. Three cubes are left loose. Put the new stick on the left with the other sticks.

You started with two sticks and one stick. Count the new stick too. You now have four sticks and three loose cubes.

$$`28+15=43`

*Lean.* thirteenLoose.
-/

theorem thirteenLoose :
    count 2 8 = 28 ∧ count 1 5 = 15 ∧
    8 + 5 = 13 ∧ 8 + 2 = 10 ∧ 5 - 2 = 3 ∧
    2 + 1 + 1 = 4 ∧ count 4 3 = 43 ∧
    28 + 15 = 43 := by
  decide

/-!
*Theorem 10.3.* Add the loose cubes together and the sticks together. If you have ten or more loose cubes, you can trade ten of them for one extra stick. The total stays the same.

*Proof.* First sort all the cubes into the two spaces. You have kept each stick and each loose cube from both numbers. Nothing has been counted twice.

For the trade, choose ten loose cubes. Pick up those ten and snap them together. The loose side has ten fewer cubes. The stick side has one more stick, worth ten cubes. All the same cubes are on the desk. Changing how we group them is called regrouping.

*Lean.* joinCubes, buildStick, addWithTrade.
-/

theorem joinCubes (a b c d : Nat) :
    count a b + count c d =
      count (a+c) (b+d) := by
  unfold count
  omega

theorem buildStick (t u : Nat) (h : 10 ≤ u) :
    count t u = count (t+1) (u-10) := by
  unfold count
  omega

theorem addWithTrade (a b c d : Nat)
    (h : 10 ≤ b+d) :
    count a b + count c d =
      count (a+c+1) (b+d-10) := by
  rw [joinCubes]
  exact buildStick _ _ h

/-!
*Theorem 10.4.* If each friend starts with at most nine loose cubes, you will need to build at most one new stick.

*Proof.* The most loose cubes you could have is nine from each friend. That makes eighteen. If you can build a stick, use ten cubes. Even with eighteen to start, only eight would be left loose. Eight is too few for a second stick.

*Lean.* oneNewStick.
-/

theorem oneNewStick (x y : Nat) (a : x ≤ 9)
    (b : y ≤ 9) :
    x+y ≤ 18 ∧ (10 ≤ x+y → x+y-10 ≤ 8) := by
  omega

/-!
*Figure 10. Loose cubes become a stick.*

Find the ten loose cubes that will make the new stick. Keep track of the ones that stay loose.

## Exercises

*Exercise 10.1.* Which sum needs a new stick, $`41+27` or $`46+27`? Find both sums.

*Hint.* Check the loose side first. The sticks you start with are the same for both sums.

*Solution 10.1.* In the first sum, one and seven make eight. Keep the six sticks and eight loose cubes. That makes $`68`. In the second sum, six and seven make thirteen. Build one new stick and leave three loose. Seven sticks and three loose cubes make $`73`.

*Lean.* chooseTrade.
-/

theorem chooseTrade :
    1 + 7 = 8 ∧ 8 < 10 ∧ 4 + 2 = 6 ∧
    41 + 27 = 68 ∧ 6 + 7 = 13 ∧
    count 6 13 = count 7 3 ∧ 46 + 27 = 73 := by
  decide

/-!
*Exercise 10.2.* Ana adds $`36+18`. She writes $`14` for the ones, leaves four loose cubes, and says the answer is $`44`. Where did a stick go?

*Hint.* Ask Ana to point to the ten cubes she took from the fourteen.

*Solution 10.2.* Six and eight make fourteen. Ana has four loose cubes after the trade. The ten other cubes made a stick. Put it beside the three sticks and the one stick she started with. That gives five sticks. The answer is $`54`, ten more than Ana's answer.

*Lean.* anasStick.
-/

theorem anasStick :
    6 + 8 = 14 ∧ 14 - 10 = 4 ∧
    3 + 1 + 1 = 5 ∧ count 5 4 = 54 ∧
    36 + 18 = 54 ∧ 44 + 10 = 54 := by
  decide

/-!
*Exercise 10.3.* You have $`54` cubes. Your friend brings $`46`. How many sticks can you put away? How many loose cubes are left?

*Hint.* Four and six fit together exactly.

*Solution 10.3.* Four and six make ten. Snap them into one stick with no loose cubes left. Count five sticks from your pile, four from your friend and the new one. That is ten sticks. Ten groups of ten make one hundred. You can put away ten sticks and write $`54+46=100`.

*Lean.* fullBox.
-/

theorem fullBox :
    4 + 6 = 10 ∧ 5 + 4 + 1 = 10 ∧
    count 10 0 = 100 ∧ 54 + 46 = 100 := by
  decide

/-!
*Exercise 10.4.* Write $`1`, $`3`, $`5` and $`8` on four little cards. Use each card once to make two numbers with two digits each. Can you make them add up to $`71`? Find two ways. Swapping the order of the two whole numbers does not count as a new way.

*Hint.* Start with the ones. What two cards could make a new ten and leave just one loose cube?

*Solution 10.4.* The two smallest cards give $`1+3=4`. Even the two biggest give only $`5+8=13`. So the ones cannot add to just one. To finish with a one in the ones place, they must add to eleven.

Put $`3` and $`8` in the ones places. Put $`1` and $`5` in the tens places. Try $`13+58`. The eleven ones give one new ten and one loose cube. Count the tens now. One, five and the new ten make seven tens. You have $`71`.

Swap just the two ones cards. Now you have $`18+53`. The ones still make eleven and the tens still make seven after the trade. Another $`71`!

*Lean.* cardOnes, cardSums.
-/

theorem cardOnes (x y : Nat)
    (a : x = 1 ∨ x = 3 ∨ x = 5 ∨ x = 8)
    (b : y = 1 ∨ y = 3 ∨ y = 5 ∨ y = 8)
    (e : x ≠ y) :
    4 ≤ x+y ∧ x+y ≤ 13 ∧
    ((x+y)%10 = 1 → x+y = 11) := by
  omega

theorem cardSums :
    1 + 3 = 4 ∧ 5 + 8 = 13 ∧ 3 + 8 = 11 ∧
    count 6 11 = count 7 1 ∧ 1 + 5 + 1 = 7 ∧
    13 + 58 = 71 ∧ 18 + 53 = 71 := by
  decide +kernel

/-!
# 11. Open a ten to take away ones

You have built a little town with ten-sticks and loose cubes. A friend wants some of your cubes for a bridge. You know you have enough cubes in all. But what if your friend needs more loose cubes than you can see?

Keep the sticks on the left and the loose cubes on the right. Put an empty mat in front of you. When you take cubes away, move them to the mat. Then you can see what you gave away and what you kept.

## When you have enough ones

*Example 11.1.* Start with $`68` cubes and give away $`24`. You keep $`44`.

*Proof.* Start with six sticks and eight loose cubes. Your friend needs two sticks and four loose cubes.

Move four loose cubes to the mat. You have four loose cubes left. Move two sticks to the mat. You have four sticks left. The four sticks and four loose cubes make $`44`.

$$`68-24=44`

To check, count what is on the mat. Two sticks and four loose cubes make the $`24` you meant to give away.

*Lean.* bridgeStart.
-/

theorem bridgeStart :
    count 6 8 = 68 ∧ count 2 4 = 24 ∧
    8 - 4 = 4 ∧ 6 - 2 = 4 ∧
    count 4 4 = 44 ∧ 68 - 24 = 44 := by
  decide

/-!
## When you need more ones

*Example 11.2.* Start with $`52` cubes and give away $`27`. You keep $`25`.

*Proof.* Build five sticks and set two loose cubes beside them. You want to give away seven loose cubes. You see only two.

Open one stick. Put its ten cubes next to the two loose cubes. Count again. Now you have four sticks and twelve loose cubes. They still make $`52`.

Move seven loose cubes to the mat. Five are left. Move two sticks to the mat. You took them from four sticks, so two sticks are left. Two tens and five ones make $`25`.

$$`52-27=25`

*Lean.* openedStick.
-/

theorem openedStick :
    count 5 2 = 52 ∧ 2 < 7 ∧
    count 4 12 = 52 ∧ 12 - 7 = 5 ∧
    4 - 2 = 2 ∧ count 2 5 = 25 ∧
    52 - 27 = 25 := by
  decide

/-!
*Theorem 11.3.* If you have a stick to open, you can trade it for ten loose cubes. Your total stays the same.

*Proof.* Pick up just one stick. You have one fewer stick on the desk. Now pull its ten cubes apart and put all ten back on the desk. You put back exactly the cubes you picked up. Count the smaller pile of sticks and the bigger pile of loose cubes. Together they are worth just as much as before.

*Lean.* openTen.
-/

theorem openTen (t u : Nat) (h : 1 ≤ t) :
    count t u = count (t-1) (u+10) := by
  unfold count
  omega

/-!
*Theorem 11.4.* If you have enough cubes for the gift, you can check your subtraction by adding back the gift.

*Proof.* Think about both kinds of gifts. If you had enough ones, you took the sticks and loose cubes straight from the two piles. If you opened a stick, you took them from the two piles after the trade. Either way, the mat holds exactly the gift.

Slide everything from the mat back to your own pile. You have what you kept plus everything you gave away. Those two groups have all the cubes you started with. For the bridge gift of $`27`, put the cubes back with the $`25` you kept. The sum is $`52`.

*Lean.* removeGroups, removeAfterTrade, backToTown, checkGift.
-/

theorem removeGroups (t u a b : Nat)
    (ht : a ≤ t) (hu : b ≤ u) :
    count t u - count a b = count (t-a) (u-b) := by
  unfold count
  omega

theorem removeAfterTrade (t u a b : Nat)
    (ht : a < t) (hu : b ≤ u+10) :
    count t u - count a b =
      count (t-1-a) (u+10-b) := by
  rw [openTen t u (by omega)]
  exact removeGroups _ _ _ _ (by omega) hu

theorem backToTown : 25 + 27 = 52 := by
  decide

theorem checkGift (start gift : Nat)
    (h : gift ≤ start) :
    start - gift + gift = start := by
  omega

/-!
*Figure 11. Unpack before you take away.*

Point to the ten that opens. Find all the ones you can now use. Which ones will you take?

## Exercises

*Exercise 11.1.* Find $`70-34`. How can you take away four ones when the ones space starts empty?

*Hint.* Open a stick before you give away any cubes.

*Solution 11.1.* Seven sticks become six sticks and ten loose cubes. Give away four loose cubes. Six are left. Give away three sticks from the six. Three sticks are left. You have $`36`. Check by adding $`36+34=70`.

*Lean.* emptyOnes.
-/

theorem emptyOnes :
    count 7 0 = count 6 10 ∧ 10 - 4 = 6 ∧
    6 - 3 = 3 ∧ count 3 6 = 36 ∧
    70 - 34 = 36 ∧ 36 + 34 = 70 := by
  decide

/-!
*Exercise 11.2.* Jo opens a stick to work out $`61-18`. Jo counts eleven loose cubes but still draws six sticks. What should Jo fix?

*Hint.* Which stick became ten loose cubes?

*Solution 11.2.* Cross out the stick that Jo opened. Five sticks and eleven ones make $`61`. Take eight from eleven to leave three. Take one stick from five to leave four. The answer is $`43`. If Jo kept all six sticks as well as eleven ones, the drawing would show $`71`.

*Lean.* joFix.
-/

theorem joFix :
    count 5 11 = 61 ∧ 11 - 8 = 3 ∧
    5 - 1 = 4 ∧ count 4 3 = 43 ∧
    61 - 18 = 43 ∧ count 6 11 = 71 := by
  decide

/-!
*Exercise 11.3.* You started with $`45` cubes. After a gift you had $`19`. How many did you give away? Check your answer on the mat.

*Hint.* Set aside the nineteen you kept. The rest went to your friend.

*Solution 11.3.* Open one of the four sticks. That gives three sticks and fifteen loose cubes. Set aside one stick and nine ones. The gift has two sticks and six ones. You gave away $`26`. Check by sliding the gift back. The nineteen you kept plus twenty-six makes forty-five.

*Lean.* hiddenGift.
-/

theorem hiddenGift :
    count 3 15 = 45 ∧ 3 - 1 = 2 ∧
    15 - 9 = 6 ∧ 45 - 19 = 26 ∧
    45 - 26 = 19 ∧ 19 + 26 = 45 := by
  decide

/-!
*Exercise 11.4.* A magician builds a number with eight sticks and some loose cubes. She writes its two digits on a card. Then she swaps the digits to make the number of cubes she will give away.

You see her open one stick to make more ones. After the gift she has four sticks and five loose cubes. What number was on her card? How big was the gift?

*Hint.* Count the sticks just after she opened one. How many sticks had to go into the gift to leave four?

*Solution 11.4.* Opening one of the eight sticks left seven sticks. The magician kept four, so she gave away three sticks.

That three is the tens digit of the gift. Before she swapped the digits, the three was in the ones place. Her card said $`83`. The gift was $`38`.

Check the magic. Eight sticks and three loose cubes became seven sticks and thirteen loose cubes. Take away three sticks and eight loose cubes. Four sticks and five loose cubes remain. That is $`45`, just as you saw.

*Lean.* magicTrade, magicCard.
-/

theorem magicTrade :
    8 - 1 = 7 ∧ 7 - 4 = 3 ∧
    count 8 3 = 83 ∧ count 3 8 = 38 ∧
    count 7 13 = 83 ∧ 7 - 3 = 4 ∧
    13 - 8 = 5 ∧ 83 - 38 = 45 := by
  decide +kernel

theorem magicCard (ones : Nat)
    (fits : count ones 8 ≤ count 8 ones)
    (left : count 8 ones - count ones 8 = 45) :
    ones = 3 := by
  unfold count at *
  omega

/-!
# 12. A small move to a round number

Ten, twenty, thirty, forty. Say the next few numbers in that counting song. We will call these round tens. When a number is close to a round ten, a small move can help you do a sum in your head.

Try these moves with two piles of counters. Later, use two fingers to mark places on a number line. Each time you make a move, ask yourself what you want to keep the same. Some people call this trick compensation. That long word means making up for a change you made.

## Move counters to add

*Example 12.1.* You have $`28` red counters and $`36` blue counters. There are $`64` counters in all.

*Proof.* Make one pile of each color. The red pile needs two more counters to reach thirty. Slide two blue counters into that pile. Now the first pile has thirty counters. The other pile has $`36-2=34`.

Look at the first pile. It has two blue counters in it now. You can tell which ones moved.

No counter has left the desk. You can count the same counters in their new piles. Add three tens to $`34` to get $`64`.

$$`28+36=30+34=64`

*Lean.* moveAcross, redAndBlue.
-/

theorem moveAcross (x y step : Nat)
    (enough : step ≤ y) :
    x + y = (x + step) + (y - step) := by
  omega

theorem redAndBlue :
    28 + 2 = 30 ∧ 36 - 2 = 34 ∧
    28 + 36 = 30 + 34 ∧ 30 + 34 = 64 := by
  decide

/-!
## Take a little extra, then put it back

*Example 12.2.* A jar holds $`64` buttons. You need to take out $`19`. You will leave $`45` in the jar.

*Proof.* Take out twenty buttons for a moment. That leaves $`64-20=44`. Twenty is one more than nineteen. You took one too many. Put one button back into the jar.

Count both groups. You are holding nineteen buttons, as you wanted. In the jar there are $`44+1=45`.

$$`64-19=64-20+1=45`

*Lean.* giveBack, buttonJar.
-/

theorem giveBack (start wanted extra : Nat)
    (enough : wanted + extra ≤ start) :
    start - wanted =
      start - (wanted + extra) + extra := by
  omega

theorem buttonJar :
    64 - 20 = 44 ∧ 20 - 1 = 19 ∧
    44 + 1 = 45 ∧ 64 - 19 = 45 := by
  decide

/-!
## Slide both ends of a gap

*Example 12.3.* The gap from $`29` to $`63` is $`34` steps. You can find it by measuring from $`30` to $`64`.

*Proof.* Mark $`29` with one finger and $`63` with another. Picture a strip of paper that fits between your fingers. Slide the strip one step to the right, moving both fingers with it.

Your first finger lands on $`30`. Your second lands on $`64`. The strip has the same length as before. From thirty to sixty is thirty steps. Four more steps bring you to sixty-four.

$$`63-29=64-30=34`

*Lean.* stripMove.
-/

theorem stripMove :
    29 + 1 = 30 ∧ 63 + 1 = 64 ∧
    60 - 30 = 30 ∧ 64 - 60 = 4 ∧
    30 + 4 = 34 ∧ 64 - 30 = 34 ∧
    63 - 29 = 64 - 30 := by
  decide

/-!
*Theorem 12.4.* When both ends of a gap move the same number of steps in the same direction, the gap stays the same. Stay on the number line from zero to one hundred.

*Proof.* Try moving right. The far end goes ahead a few steps. This adds those steps to the gap. Now the near end catches up by just as many steps. The extra part of the gap is gone.

To move left, slide the same strip back. The two ends return together. Neither move changes the length of the strip.

*Lean.* slideRight, slideLeft.
-/

theorem slideRight (lo hi step : Nat)
    (order : lo ≤ hi) (room : hi+step ≤ 100) :
    hi+step-lo = hi-lo+step ∧
    (hi+step)-(lo+step) = hi-lo ∧
    lo+step ≤ 100 := by
  omega

theorem slideLeft (lo hi step : Nat)
    (order : lo ≤ hi) (room : step ≤ lo) :
    (hi-step)-(lo-step) = hi-lo := by
  omega

/-!
*Figure 12. Move the whole jump.*

Trace the two jumps. Compare the starting points and then the landing points. What moved by one?

## Exercises

*Exercise 12.1.* Find $`39+42` by moving just one counter. Which pile gives it away?

*Hint.* Make the first pile into four tens.

*Solution 12.1.* Take one from the pile of $`42` and slide it to the pile of $`39`. Now you have $`40` and $`41`. Four tens and four tens make eight tens. Keep the last one too. The answer is $`81`.

*Lean.* oneCounter.
-/

theorem oneCounter :
    39 + 1 = 40 ∧ 42 - 1 = 41 ∧
    39 + 42 = 40 + 41 ∧
    count 8 1 = 81 ∧ 40 + 41 = 81 := by
  decide

/-!
*Exercise 12.2.* Bo wants to find $`72-31`. Bo slides both fingers one step to the left. Where do they land? What is the gap?

*Hint.* Start with your fingers at $`31` and $`72`.

*Solution 12.2.* The first finger goes from $`31` to $`30`. The other goes from $`72` to $`71`. Take three tens from $`71` to get $`41`. The gap was $`41` steps before the slide too.

*Lean.* boSlide.
-/

theorem boSlide :
    31 - 1 = 30 ∧ 72 - 1 = 71 ∧
    72 - 31 = 71 - 30 ∧ 71 - 30 = 41 := by
  decide

/-!
*Exercise 12.3.* Lin says, “I can change $`56-18` to $`56-20`. My answer is $`36`.” Fix the answer in two ways.

*Hint.* Try putting some back. Then try sliding both ends of a gap.

*Solution 12.3.* Lin took two too many. Put two back to get $`36+2=38`.

For the second way, move both ends two steps to the right. Eighteen becomes twenty and fifty-six becomes fifty-eight. Now $`58-20=38`. Both ways give the same answer.

*Lean.* linChecks.
-/

theorem linChecks :
    56 - 20 = 36 ∧ 20 - 18 = 2 ∧
    36 + 2 = 38 ∧ 56 - 18 = 38 ∧
    18 + 2 = 20 ∧ 56 + 2 = 58 ∧
    58 - 20 = 38 := by
  decide

/-!
*Exercise 12.4.* Two sums on a board both start with $`53` and use $`29`. One says $`53+29`. The other says $`53-29`.

A teacher changes both copies of $`29` to $`30`. She hands you two cards, $`52` and $`54`. Use one card in place of each $`53` so that both answers stay the same. Which card goes where?

*Hint.* For adding, imagine two piles of counters. For taking away, imagine the ends of a paper strip.

*Solution 12.4.* For $`53+29`, slide one counter from the first pile to the second. The first pile goes down to $`52` as the second goes up to $`30`. Use the $`52` card. Now $`52+30=82`.

For $`53-29`, move the near end of the strip from $`29` to $`30`. The far end must move one step to the right too, from $`53` to $`54`. Use the $`54` card. Now $`54-30=24`.

Check the original answers. They are $`82` and $`24`. Putting the cards the other way round would give $`84` and $`22`. Both answers would change!

*Lean.* matchCards.
-/

theorem matchCards :
    53 - 1 = 52 ∧ 29 + 1 = 30 ∧
    53 + 1 = 54 ∧
    53 + 29 = 82 ∧ 52 + 30 = 82 ∧
    53 - 29 = 24 ∧ 54 - 30 = 24 ∧
    54 + 30 = 84 ∧ 52 - 30 = 22 ∧
    84 ≠ 82 ∧ 22 ≠ 24 := by
  decide +kernel

end S2.Trade

/-!
# 13. What happened first?
-/

namespace S2.Stories

/-!
Someone left a note by the bird feeder. It says, “Eight came. Five flew away.” How many birds are there now?

Hold on. Did the note tell us how many birds were there when the story began? Read it again. Ask someone to choose a starting number and act the story out with buttons.

## Three pictures

Draw a box for the start, one for the middle and one for the end. Put a little arrow between each pair of boxes. Say aloud what happens as you cross each arrow.

*Example 13.1.* There were 12 birds. Eight landed. Then five flew away. The middle picture has 20 birds. The last has 15.

*Proof.* Start with twelve marks. Add eight marks to finish a second ten. You now have two tens. Cross out five of the marks from the second ten. A full ten and five more marks stay on the page. Write $`12+8=20` and $`20-5=15` under the arrows.

*Lean.* birds.

The note now has a place for every number. Which number belongs in a box? Which belongs on an arrow?
-/

theorem birds :
    12 + 8 = 20 ∧ 5 ≤ 20 ∧ 20 - 5 = 15 := by
  decide +kernel

/-!
## A shorter way

*Example 13.2.* Suppose we start with any number of birds. Eight land and five fly away. We finish with three more than we had at the start.

*Proof.* Make eight new marks in a little group. To count how many birds remain, we can cross out any five marks from the whole picture. Cross them out in this little group. Three new marks survive, and all the old marks are still there. This counts the birds even if we do not know which birds flew away.

*Lean.* threeExtra.

Try telling this story with a friend. One of you draws pictures. The other says how the count changes. Switch jobs when you hear the word “then.”
-/

theorem threeExtra (start : Nat) :
    5 ≤ start + 8 ∧ start + 8 - 5 = start + 3 := by
  omega

/-!
## Can we swap the arrows?

*Example 13.3.* A shelf holds 14 books. Taking away six and then putting on nine gives the same final count as putting on nine and then taking away six. The middle counts are different.

*Proof.* In the first story, $`14-6=8` and $`8+9=17`. In the second, $`14+9=23` and $`23-6=17`. Eight and 23 make very different middle pictures. Both stories can happen because the shelf starts with enough books for the first loan.

*Lean.* shelf.

*Example 13.4.* A different shelf starts with four books. We cannot take six from it first. We can put on nine and then take six.

*Proof.* Four is less than six. Now put nine books on the shelf. Four and nine make 13. We have enough, and taking six leaves seven.

*Lean.* smallShelf.

If the objects are real, pause at each arrow. Are there enough things to do what the arrow says? A calculation on paper should tell a story that can happen.
-/

theorem shelf :
    6 ≤ 14 ∧ 14 - 6 = 8 ∧ 8 + 9 = 17 ∧
    14 + 9 = 23 ∧ 6 ≤ 23 ∧ 23 - 6 = 17 ∧
    (8 : Nat) ≠ 23 := by
  decide +kernel

theorem smallShelf :
    4 < 6 ∧ 4 + 9 = 13 ∧ 6 ≤ 13 ∧ 13 - 6 = 7 := by
  decide +kernel

/-!
*Figure 13. The bird feeder.*

Read the top of each arrow as an action. Read the number in each box as a count of birds.

## Exercises

*Exercise 13.1.* There are 23 marbles in a tin. Eli puts in seven. Jo takes out 12. What goes in the middle box? How many marbles are left?

*Hint.* Stop when Eli lets go.

*Solution 13.1.* Seven fills the next ten, so the middle box shows 30. Take out ten to reach 20, then two more. The tin holds 18 marbles.

*Lean.* marbles.

*Exercise 13.2.* Six children get on an empty bus. At the next stop eight want to get off. Can the driver’s story be right? How many more children would have needed to be on board for eight to get off?

*Hint.* Find the first arrow that will not work.

*Solution 13.2.* There are only six on board. Eight is too many. Two more would bring the count to eight. Even one more would still leave the group short.

*Lean.* bus.

*Exercise 13.3.* A child gives away five shells and then finds five. What can you tell about the final number without knowing the first number?

*Hint.* What must be true before the gift?

*Solution 13.3.* The child must have had at least five. Put five marks aside for the gift. The five new marks fit those spaces exactly. The final count matches the starting count.

*Lean.* shells.
-/

theorem marbles :
    23 + 7 = 30 ∧ 12 ≤ 30 ∧
    30 - 10 = 20 ∧ 20 - 2 = 18 ∧ 30 - 12 = 18 := by
  decide +kernel

theorem bus :
    0 + 6 = 6 ∧ 6 < 8 ∧ 6 + 2 = 8 ∧ 6 + 1 < 8 := by
  decide +kernel

theorem shells (start : Nat) (gift : 5 ≤ start) :
    start - 5 + 5 = start := by
  omega

/-!
*Exercise 13.4.* A box has some chalks. Ten more go in. Then seven are used up. At the end there are 18. Bea thinks she must start with 21 because 18 and three make 21. Find the starting count. Show exactly where Bea changed the story.

*Hint.* Draw three boxes. Write 18 in the last one. Trace the arrows with your finger from right to left.

*Solution 13.4.* Put the seven used chalks back. Now you have 25 in the middle picture. Take away the ten that came in. That leaves 15 in the first picture. Check it forward. Fifteen grows to 25 and drops to 18.

The whole trip adds three to the starting number. To travel backward, Bea needs to take three away. If she had started with 21, adding ten and using seven would have left 24.

*Lean.* chalkTrip, chalkStart.
-/

theorem chalkTrip :
    18 + 7 = 25 ∧ 25 - 10 = 15 ∧
    15 + 10 - 7 = 18 ∧ 21 + 10 - 7 = 24 ∧
    18 - 3 = 15 ∧ 18 + 3 = 21 ∧ 24 ≠ 18 := by
  decide +kernel

theorem chalkStart (n : Nat) :
    n + 10 - 7 = n + 3 ∧
    (n + 10 - 7 = 18 ↔ n = 15) := by
  omega

/-!
# 14. Two sides of the sign

Maya wrote $`9+4=8+5` on her slate. Will says the answer has to go right after the equals sign. Maya points to a balance. Can you settle the question with a handful of cubes?

## Same amount

The equals sign means “has the same value as.” Each side can tell a little story of its own. Read Maya’s slate from right to left. Does it ask for the same comparison?

*Example 14.1.* Nine cubes and four cubes have the same total as eight cubes and five cubes.

*Proof.* Lay down nine red cubes next to four blue ones. Push the last red cube across the gap to sit next to the blue ones. Now the groups have eight and five. No cube left the table. Count either way and you get 13.

*Lean.* moveOne.

Imagine a string between the two groups. Sliding the string changes where the groups meet. Keep an eye on the ends of the row.
-/

theorem moveOne :
    9 + 4 = 13 ∧ 8 + 5 = 13 ∧
    9 + 4 = 8 + 5 ∧ 8 + 5 = 9 + 4 := by
  decide +kernel

/-!
## A window on the left

Cut a small square of paper. Use it to hide one number in a true number sentence. Ask a friend to find the missing number. Your friend may want to hide the equals sign instead. What question could you ask then?

*Example 14.2.* A hidden number plus six equals $`20-3`. The hidden number has to be 11.

*Proof.* Finish the side we can see. Take three from 20 to get 17. Six of the 17 places belong to the visible six. That leaves 11 places for the hidden number. Check by adding. Eleven and six do make 17. If you take six back from the total, you can get only 11.

*Lean.* windowCheck, windowOnly.
-/

theorem windowCheck :
    20 - 3 = 17 ∧ 17 - 6 = 11 ∧
    11 + 6 = 20 - 3 := by
  decide +kernel

theorem windowOnly (hidden : Nat)
    (matchSides : hidden + 6 = 20 - 3) :
    hidden = 11 := by
  omega

/-!
## Fix one slip

*Example 14.3.* Will writes $`27+8=35-2`. His left side is two too big for his right side. Replacing eight with six fixes the sentence.

*Proof.* Count on three and then five from 27. You reach 35. On the right take two from 35 to get 33. The gap from 33 to 35 is two. Make the left side two smaller. Adding six to 27 gives 33. The two sides now agree.

*Lean.* fixSlip.

*Theorem 14.4.* When two sides match, adding the same number to both sides keeps them equal.

*Proof.* Put each side in a row. Pair up the objects, one from each row. Nothing sticks out because the counts match. Add the new objects to each row, one pair at a time. Every old pair stays together, and every new pair has a partner on each side. The rows still match.

*Lean.* sameExtra.
-/

theorem fixSlip :
    27 + 3 + 5 = 35 ∧ 27 + 8 = 35 ∧
    35 - 2 = 33 ∧ 33 + 2 = 35 ∧
    27 + 8 ≠ 35 - 2 ∧ 27 + 6 = 35 - 2 := by
  decide +kernel

theorem sameExtra (left right more : Nat)
    (paired : left = right) :
    left + more = right + more := by
  rw [paired]

/-!
*Figure 14. A boundary that moves.*

Find the cube that changed groups. Check that you can still pair every cube in the first row with one in the second.

## Exercises

*Exercise 14.1.* Is $`18-9=4+5` true? Read the sentence in the other direction too.

*Hint.* Find the value on each side.

*Solution 14.1.* Take nine from 18 and nine are left. Four and five also make nine. So either way round, the sign is telling the truth.

*Lean.* eitherWay.

*Exercise 14.2.* Which number can hide behind the window in $`16-\square=7+3`?

*Hint.* What must be left after taking away?

*Solution 14.2.* Seven and three make ten. Cover six of 16 to leave ten. The six covered places account for everything above ten, so the missing number is six.

*Lean.* coverSix, coverOnly.

*Exercise 14.3.* In $`15+6=14+7` a friend adds one to the 15 and one to the 6. How much must you add on the right to keep the balance?

*Hint.* Put a different color on each new cube.

*Solution 14.3.* Both sides began at 21. The new left side is $`16+7=23`. The right side needs two more cubes, one for each change.

*Lean.* twoMore.
-/

theorem eitherWay :
    18 - 9 = 9 ∧ 4 + 5 = 9 ∧
    18 - 9 = 4 + 5 ∧ 4 + 5 = 18 - 9 := by
  decide +kernel

theorem coverSix :
    7 + 3 = 10 ∧ 16 - 6 = 7 + 3 := by
  decide +kernel

theorem coverOnly (n : Nat)
    (h : 16 - n = 7 + 3) : n = 6 := by
  omega

theorem twoMore :
    15 + 6 = 21 ∧ 14 + 7 = 21 ∧
    16 + 7 = 23 ∧ 14 + 7 + 2 = 16 + 7 := by
  decide +kernel

/-!
*Exercise 14.4.* Two boxes hide the very same number. One box plus the other equals $`30-4`. Work out the number. Then imagine that the two boxes may hide different numbers. Find two ways to fill them.

*Hint.* Share the total between two plates. Give one counter to each plate every time.

*Solution 14.4.* We need a total of 26. Give each plate ten counters. There are six left to share, three for each plate. Both boxes must hold 13. A smaller pair of matching numbers would make less than 26, and a bigger matching pair would make more.

Now lift the rule about matching. Slide one counter from the first plate to the second. You get 12 and 14, still 26. Slide another to get 11 and 15. The total stayed the same even though both parts changed.

*Lean.* equalBoxes, twoFillings.
-/

theorem equalBoxes (n : Nat) :
    (n + n = 30 - 4 ↔ n = 13) ∧
    (n < 13 → n + n < 26) ∧
    (13 < n → 26 < n + n) := by
  omega

theorem twoFillings :
    30 - 4 = 26 ∧ 26 - 10 - 10 = 6 ∧
    3 + 3 = 6 ∧ 10 + 3 = 13 ∧
    12 + 14 = 26 ∧ 11 + 15 = 26 := by
  decide +kernel

/-!
# 15. The little shop

Open a shop on a rug. Use paper tokens for money. Each token is worth one point. You can bundle ten tokens with a rubber band. A shopkeeper may open the bundle whenever a customer needs change.

Write price tags for three things. A kite costs 27 points. A spool of string costs eight. A paper star costs 16. Take turns being the customer and the shopkeeper.

## Count the change back

*Example 15.1.* Ada buys one kite. She hands over 50 points. She should get 23 points back.

*Proof.* Start at the price, 27. Hand back three tokens to get to 30. Give back one bundle to reach 40 and one more to reach 50. Ada has three loose tokens and two bundles in her hand. That is 23 points. Check the whole payment. The 27 in the till and the 23 in change make 50.

*Lean.* kite.

Try it with the tokens. As you count up, say the running total out loud. Then ask the customer to count just the pieces of change. Listen for the two different numbers at the end.
-/

theorem kite :
    27 + 3 = 30 ∧ 30 + 10 = 40 ∧
    40 + 10 = 50 ∧ 3 + 10 + 10 = 23 ∧
    27 + 23 = 50 ∧ 50 - 27 = 23 := by
  decide +kernel

/-!
## One bill or two

*Example 15.2.* Ada changes her mind. She wants the kite and the string. If she starts with 50 points, buying both at once leaves her with 15 points. Buying them one at a time does too.

*Proof.* Put both price tags together. The bill is $`27+8=35`. Pay three bundles and five loose tokens. You have 15 left. For two visits, start again with 50. The kite leaves 23. Now pay eight out of those 23. You still finish with 15.

*Lean.* oneBill.

*Theorem 15.3.* You have enough points for two items together. Whether you pay the whole bill or pay first for one and then for the other, you can finish the shopping and keep the same change.

*Proof.* Lay out your points. Circle enough for the first item, then enough for the second. You can draw both circles because the total bill fits. Paying for both takes away the two circles. Paying in two steps takes away one circle and then the other. The points outside both circles are the change either way.

*Lean.* shopRule.
-/

theorem oneBill :
    27 + 8 = 35 ∧ 35 ≤ 50 ∧ 50 - 35 = 15 ∧
    8 ≤ 23 ∧ 23 - 8 = 15 ∧
    50 - 27 - 8 = 50 - (27 + 8) := by
  decide +kernel

theorem shopRule (purse first second : Nat)
    (enough : first + second ≤ purse) :
    first ≤ purse ∧ second ≤ purse - first ∧
    purse - first - second =
      purse - (first + second) := by
  omega

/-!
## Check before you pay

*Example 15.4.* Ada cannot add a paper star to her kite and string for 50 points. She is just one point short.

*Proof.* The first two tags add to 35. Add ten of the star’s 16 points to reach 45. Add the other six to reach 51. The bill is bigger than 50, and $`50+1=51`.

*Lean.* shortOne.

When you are the shopkeeper, give your customer time to check. Can they see a way to change the shopping list so it fits?
-/

theorem shortOne :
    35 + 10 = 45 ∧ 45 + 6 = 51 ∧
    27 + 8 + 16 = 51 ∧ 50 < 51 ∧ 50 + 1 = 51 := by
  decide +kernel

/-!
*Figure 15. A shop on a rug.*

Choose two price tags. Put one finger on each. Show a friend how you would count the bill.

## Exercises

*Exercise 15.1.* Buy a star and string with 30 points. How much change do you get?

*Hint.* Count from the bill up to 30.

*Solution 15.1.* Sixteen and eight make 24. Count six more to reach 30. The change is six points.

*Lean.* starString.

*Exercise 15.2.* A friend gives you 12 in change for a kite paid with 40. Is that right? If it is wrong, fix it.

*Hint.* Put the price and the change back together.

*Solution 15.2.* The price and the change make $`27+12=39`. There is one point missing. With 13 back, the two parts make 40.

*Lean.* till.

*Exercise 15.3.* You have 40 points. Pick two different items. Find all the pairs you can afford.

*Hint.* First look at pairs with a kite. Then try the pair without it.

*Solution 15.3.* A kite with string costs 35 and fits. A kite with a star costs 43, too much. The last pair, string and a star, costs 24 and fits. You have two choices.

*Lean.* pairs.
-/

def prices : List Nat := [27 + 8, 27 + 16, 8 + 16]

theorem starString :
    16 + 8 = 24 ∧ 24 + 6 = 30 ∧
    30 - (16 + 8) = 6 := by
  decide +kernel

theorem till :
    27 + 12 = 39 ∧ 39 + 1 = 40 ∧
    27 + 13 = 40 ∧ 40 - 27 = 13 := by
  decide +kernel

theorem pairs :
    prices = [35, 43, 24] ∧
    prices.filter (fun n => n ≤ 40) = [35, 24] := by
  decide +kernel

/-!
*Exercise 15.4.* The shopkeeper offers two deals for a kite and string. With a red ticket, take five points off the whole bill. With a green ticket, take three off each price. You may use only one ticket. Which will leave you more change from 40 points? How much more?

*Hint.* Make two bills on separate slips of paper. Draw the red ticket once. Mark each price that the green ticket changes.

*Solution 15.4.* The red ticket takes the bill from 35 down to 30. That leaves ten points. With the green ticket, the kite costs 24 and the string costs five. Together they cost 29. You get 11 back, one point more than with red.

Look at the savings too. Three and three make six points saved. That is one more than the five on the red ticket.

*Lean.* tickets.
-/

theorem tickets :
    27 + 8 - 5 = 30 ∧ 40 - 30 = 10 ∧
    27 - 3 = 24 ∧ 8 - 3 = 5 ∧
    24 + 5 = 29 ∧ 40 - 29 = 11 ∧
    11 - 10 = 1 ∧ 3 + 3 = 5 + 1 := by
  decide +kernel

/-!
# 16. The ferry log

The ferry has room for 40 passengers. It leaves the dock with 26. At Pine Point, seven people get off and 12 get on. At Shell Bay, nine people get off and 14 get on. The captain keeps a log, a book of what happened.

Make your own ferry with four rows of ten squares. Move a counter for each passenger. Get everyone who wants to leave off the ferry before anyone new steps on.

## Stop at Pine Point

*Example 16.1.* The ferry leaves Pine Point with 31 people. There are nine free places.

*Proof.* Take seven off the starting count of 26. Take six to get to 20 and one more to reach 19. Put 12 aboard. One fills the second row and another ten fill the third. The last one sits in the fourth row. That gives 31 aboard. Nine places in the fourth row are still open.

*Lean.* pine.
-/

theorem pine :
    7 ≤ 26 ∧ 26 - 6 - 1 = 19 ∧ 26 - 7 = 19 ∧
    19 + 1 + 10 + 1 = 31 ∧ 19 + 12 = 31 ∧
    31 ≤ 40 ∧ 40 - 31 = 9 := by
  decide +kernel

/-!
## Stop at Shell Bay

*Example 16.2.* All 14 waiting people can get on after the nine leave. The ferry sails away with 36 passengers.

*Proof.* Cross nine names off the list of 31. That leaves 22 aboard. There are $`40-22=18` free places, enough for 14. Write $`22+14=36` in the log. Four places are still free.

*Lean.* shellBay.

*Example 16.3.* If all 14 people at Shell Bay tried to board before anyone left, the ferry would be five places short.

*Proof.* Before the nine leave, there are only nine empty places. Fourteen is five more than nine. Or add the waiting group to the 31 passengers. You get 45 people for 40 places.

*Lean.* tooSoon.

Count the passengers at the busiest moment in each story. Does the order of the actions matter to the captain?
-/

theorem shellBay :
    9 ≤ 31 ∧ 31 - 9 = 22 ∧
    40 - 22 = 18 ∧ 14 ≤ 18 ∧
    22 + 14 = 36 ∧ 36 ≤ 40 ∧ 40 - 36 = 4 := by
  decide +kernel

theorem tooSoon :
    40 - 31 = 9 ∧ 9 + 5 = 14 ∧
    31 + 14 = 45 ∧ 45 > 40 ∧ 45 - 40 = 5 := by
  decide +kernel

/-!
## A saltwater smudge

A wave splashes the log. A number vanishes. The captain remembers the total at the end but forgets how many people got on at Pine Point.

*Example 16.4.* If the other numbers in the story stay the same, only 12 fits the smudge.

*Proof.* Work backward from 36. Undo the last group getting on by taking away 14. You get 22. Undo the nine getting off by putting them back. You get 31 at Pine Point. Just before the smudged entry there were 19 people. To go from 19 to 31 takes 12. Each step tells us exactly what the previous count was. We already checked that 12 works on the trip.

*Lean.* backward, smudge.
-/

theorem backward :
    36 - 14 = 22 ∧ 22 + 9 = 31 ∧
    31 - 19 = 12 ∧
    26 - 7 + 12 - 9 + 14 = 36 := by
  decide +kernel

theorem smudge (boarding : Nat)
    (last : 26 - 7 + boarding - 9 + 14 = 36) :
    boarding = 12 := by
  omega

/-!
*Figure 16. Sailing from Shell Bay.*

Run a finger along each row of seats. Which places can the next passengers use?

## Exercises

*Exercise 16.1.* Five people want to join the ferry after Shell Bay, with nobody getting off. Can everyone fit? How many would need to wait?

*Hint.* Put a counter on each free place.

*Solution 16.1.* There are 36 aboard. Four people can join to make 40. The fifth has no place. One person has to wait.

*Lean.* nextBoat.

*Exercise 16.2.* A sailor says that each stop in the original story added five passengers to the count. Check that. How many more passengers were aboard at the end than at the beginning?

*Hint.* Pair each passenger leaving with one coming aboard.

*Solution 16.2.* At Pine Point, seven leave and 12 join. That is a gain of five. At Shell Bay, nine leave and 14 join. That is another five. Two fives make ten. The count went from 26 to 36.

*Lean.* gains.

*Exercise 16.3.* Design a final stop. Six of the 36 passengers get off. How many must get on to fill the ferry exactly? Check your plan in both directions.

*Hint.* Mark the free places before and after the six leave.

*Solution 16.3.* Start with four free places. Six more open up, making ten. Now 30 people are aboard. Ten new passengers bring that to 40. Check backward by taking ten off 40 and putting six back. That returns us to 36. A different group size would leave a gap or need extra seats.

*Lean.* fullBoat, fullOnly.
-/

theorem nextBoat :
    36 + 5 > 40 ∧ 36 + 4 = 40 ∧ 5 - 4 = 1 := by
  decide +kernel

theorem gains :
    12 - 7 = 5 ∧ 14 - 9 = 5 ∧
    31 - 26 = 5 ∧ 36 - 31 = 5 ∧
    5 + 5 = 10 ∧ 36 - 26 = 10 := by
  decide +kernel

theorem fullBoat :
    4 + 6 = 10 ∧ 36 - 6 = 30 ∧
    30 + 10 = 40 ∧ 40 - 10 + 6 = 36 := by
  decide +kernel

theorem fullOnly (group : Nat)
    (filled : 36 - 6 + group = 40) : group = 10 := by
  omega

/-!
*Exercise 16.4.* After Shell Bay, the ferry has 36 passengers. There are two lines of people waiting at the next stop. The first line has seven people and the second has five. What is the smallest number of passengers who must leave to make room for everyone? Test a plan that falls just short.

*Hint.* Count the waiting people. Check how many can sit down without anyone leaving.

*Solution 16.4.* We need 12 places for the two lines. The ferry already has four places free, so we need eight more. With eight people leaving, 28 remain. Seven more bring us to 35, and another five make 40.

If only seven leave, 29 remain and the two lines would take the count to 41. If fewer leave, there will be even less room. Eight is the smallest number that works.

*Lean.* queueTrip, queueMinimum.
-/

theorem queueTrip :
    7 + 5 = 12 ∧ 40 - 36 = 4 ∧
    12 - 4 = 8 ∧ 36 - 8 = 28 ∧
    28 + 7 = 35 ∧ 35 + 5 = 40 ∧
    36 - 7 = 29 ∧ 29 + 7 + 5 = 41 := by
  decide +kernel

theorem queueMinimum (leaving : Nat)
    (onBoard : leaving ≤ 36) :
    (36 - leaving + 7 + 5 ≤ 40 ↔ 8 ≤ leaving) ∧
    (leaving < 7 → 41 < 36 - leaving + 7 + 5) := by
  omega

end S2.Stories

/-!
# Inside a Lean proof

This guide is for the person looking at the code with a child. All the lessons are in the same source file as the checks. You can follow the story pages without running a program.

## Read the claim first

Find the first chapter in the notebook. The name shelfLine belongs to a statement about a row of buttons. Read the line after the colon. Each word red or blue stands for one button of that color. The order in the list is the order on the shelf. Then find shelfCount. This statement records how many buttons were on each tray and how many are on the shelf. One check cares about order, the other about counts.

On a line that begins with theorem, the words up to the colon give a name and sometimes the inputs. The rest, up to the proof, is the claim. Nat means a whole number starting at zero. The symbol $`\wedge` joins facts that must all hold. An equals sign between expressions makes a claim that the two values agree. A condition beside an input tells you when a rule applies.

## Examples and rules

A calculation with a particular group of buttons is a good place to start. Lean can evaluate many such statements directly. A proof that says decide asks it to use the decision procedure for the particular proposition. The kernel checks the resulting evidence.

A rule with a letter in place of the count asks for more. Find sameExtra in Chapter 14. The input paired records exactly what you know before adding to each side. Read the final line as an instruction to replace one equal value with the other. The word omega in other proofs calls an arithmetic procedure for linear statements about whole numbers and integers.

## Try changing the question

Make a copy of the source before experimenting. In the ferry story, try changing a single head count in the formal statement. Read the resulting message. Which other numbers in the picture would need to change? Work out a new version on paper before editing again.

A type checker checks the written claim. It cannot see a paper ferry or decide whether you meant passengers or empty places. To review a lesson, read its words, point to the units in the picture, and match them to the statement in the notebook. The accompanying proof map gives source lines and print pages for every check.

# Subject index

Entries give chapter and section in reading order. In the print edition, the links give page numbers.

adding two-digit numbers · 10.1, 10.2, 10.3

adding whole tens · 9.1, 9.3

adding zero · 1.2, 1.3, 2.3

altogether · 1.1, 1.3

arrows · 13.1, 13.3

backward check · 16.3, 16.4

balance · 14.1, 14.3

bill · 15.2

breaking apart · 3.1, 3.4

capacity · 16.1, 16.2

change, shopping · 15.1, 15.2

check by adding · 14.2, 15.3

checking a total · 1.3, 2.3, 3.4, 4.3

checking by adding back · 9.2, 11.2, 11.3

compare costs · 15.4

comparing two groups · 7.1

compensation · 12.1, 12.2, 12.4

count up · 15.1

counting back · 8.1

counting by twos · 4.1

counting each object once · 1.1, 1.3

counting on by tens · 9.3

counting on · 2.1, 2.2, 3.2

counting up · 7.2

double counting · 1.3, 3.4

doubles · 4.1, 4.2, 4.3

empty group · 1.2, 1.3

empty places · 16.1, 16.4

empty spaces · 3.1, 3.2

equal gaps · 12.3, 12.4

equal jumps · 8.4

equal parts · 6.4

equal rows · 4.2

equal sides · 14.1, 14.3

equals sign · 1.1, 1.3

errors · 14.3, 15.4

fact family · 6.2, 6.4

ferry · 16.1

fixing an extra jump · 8.4

gain · 13.2, 16.4

gap · 7.1, 7.2, 7.4

hidden group · 1.3, 3.3, 3.4

hidden number · 14.2, 16.3

hops · 2.1, 2.3

how many are left · 5.1, 5.4

joining groups · 1.1, 2.2

leftover counters · 3.1, 3.2, 3.4

loose pencils · 9.1, 9.3

making a new ten · 10.2, 10.3

making ten · 3.1, 3.2, 3.4

matching pairs · 7.1

middle count · 13.1, 13.3

minus sign · 5.1

missing addend · 6.1, 6.3

missing first number · 6.2, 6.4

missing hops · 2.3

missing tens · 9.3

more and fewer · 7.3

moving counters · 12.1, 12.4

near doubles · 4.1, 4.2, 4.3

number line · 2.1, 2.2, 2.3, 12.3, 12.4

one extra · 4.1, 4.2, 4.3

one hundred · 10.3

opening a ten · 11.2, 11.3

order of actions · 13.3, 16.2

packets of ten · 9.1, 9.2

pairs of items · 15.4

pairs · 4.1, 4.3

parts and whole · 6.1, 6.2

payment · 15.1

plus sign · 1.1

price tags · 15.1, 15.3

putting back extra ones · 12.2, 12.4

putting back to check · 5.3

regrouping · 10.2, 11.2

round tens · 12.1, 12.2, 12.3

same gap · 7.4

sliding both ends · 12.3, 12.4

spaces left to go · 8.2, 8.4

starting number · 2.1, 2.3, 13.1

starting with the larger number · 2.2

stop at ten · 8.1, 8.3

story problems · 13.1, 15.1, 16.1

subtracting two-digit numbers · 11.1, 11.2, 11.3

subtraction in stages · 8.2

switching order · 1.2, 2.2, 4.1

switching the parts · 6.2

take away · 5.1, 5.4

taking away whole tens · 9.2, 9.3

ten frame · 3.1, 3.2, 3.3

ten-sticks · 10.1, 10.2, 11.2

tens and ones · 9.1, 10.1, 11.1

total first · 1.3

trading a ten for ones · 11.2

two steps · 13.1, 15.2

undo a step · 16.3

zero ones · 11.3

zero, taking all · 5.2

zero, taking none · 5.2

-/
