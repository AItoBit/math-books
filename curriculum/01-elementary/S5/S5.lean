import Std

set_option doc.verso true
set_option doc.verso.suggestions false
set_option warningAsError true

/-!
# Fractions

A workshop for the kite festival

AItoBit Mathematics Series · Elementary · S5 · Working edition

# Preface

A roll of white ribbon is waiting on the cutting table. It must supply a tail for every kite in the shed. Some tails will be long and some short. The wind has carried off the cutting plan.

At the end of this book you will have a chance to make that plan again. On the way you will fold paper with Rae, measure ribbon with the tail maker and count the colors in a paper window. Keep a pencil handy. The workshop needs someone who can explain a decision before anyone makes a cut.

## What to put on the table

Bring several strips of paper of the same length, two colors, a ruler and a few buttons. Keep one strip unmarked. Lay it beside a folded strip when you want to remember how big the whole was.

You will need the counting, multiplying and sharing skills from the earlier books. When you draw a group, label it. You may be counting buttons, panels, lengths of string or even the steps between marks.

Before you start, try a game with a partner. One player folds a strip and points to a piece. The other asks questions with eyes closed. How many pieces are there? What would happen if you put them on top of each other? Did you use all the strip? Now open your eyes and check the picture. Trade jobs and play again.

## Four visits

On the first visit you will learn to name a part. A fraction has a top and a bottom number. Find out what job each one does. Try walking the same distance on a number line as you can point to on a strip.

On the second visit you will give a piece a new name without changing the paper. Draw thin lines in one color and thick lines in a second color. The lines are especially useful when two people have marked their strips in different ways.

On the third visit, join pieces and measure gaps. Keep the ends of the ruler in sight. Sometimes an entire strip has to be traded for smaller pieces before you can finish a job.

On the last visit you will work with a fraction of a collection and a fraction of a fraction. The questions will ask for different kinds of answers. Do you want a count of pieces or the size of a piece? The final job brings us back to the cutting table.

## A note for a reading partner

Offer a blank sheet before showing a hint. Invite the child to name the whole, draw a first answer and explain how to check it. A drawing of a failed attempt can be worth keeping. Ask which mark first showed the trouble.

In print, the solutions come after the questions for each chapter. In the web edition, a hint and a solution can be opened separately. Chapter 17 also has a paper window you can change on the screen.

The short notebook references lead to a collection of checked mathematical statements and their proofs in Lean 4. That part is written for an interested adult or older reader. No programming is needed to join the workshop.
-/

/-!
# 1. A fair fold
-/

namespace S5.Pieces

/-!
At the kite workshop, Rae and Sam share a paper strip. Rae wants a piece for a red kite. Sam wants a piece for a blue kite. Each asks for the same amount of paper. How could they check a fold before making a cut?

Find a long rectangle of paper. Keep it in one piece for now. Touch both short ends. Slide a finger along the long edge from one end to the other. That entire strip is the whole for this activity.

## What are we sharing?

The word “whole” names the thing we are treating as one. It could be a strip, a sheet or a box of beads. Say what your whole is before you describe a part of it.

*Example 1.1.* A strip is twelve little squares long and one square wide. Fold it so the short ends meet and the long edges line up. How much paper does each friend get?

*Proof.* Press the fold and open the strip. Count the squares from one end to the crease. There are six. Count from the crease to the other end. There are six again. The two pieces fit back over the whole because $`6+6=12`.

Fold it again to check. Each square on one side has a partner on the other side. Each friend can take one of the two equal parts. We call each part a half.

*Lean.* firstFold.
-/

def shares (whole size : Nat) (parts : List Nat) :=
  0 < size ∧ parts ≠ [] ∧ parts.sum = whole ∧
  parts.all (fun n => n == size) = true

theorem firstFold :
    shares 12 6 [6,6] ∧ 6+6 = 12 ∧
    ∀ a b : Nat, a+b = 12 → a = b → a = 6 ∧ b = 6 := by
  refine ⟨by unfold shares; decide, rfl, ?_⟩
  intro a b h e
  omega

/-!
*Example 1.2.* A second strip is twelve squares long too. This time the crease leaves five squares on one side and seven on the other. Are these halves?

*Proof.* The two pieces cover the whole. Five and seven make twelve. But lay the short piece over the longer one with their ends together. Five squares match and two stick out. The parts are unequal. Just having two pieces does not make them halves.

*Lean.* uneven.
-/

theorem uneven :
    [5,7].sum = 12 ∧ 5+2 = 7 ∧
    ¬ ∃ s, shares 12 s [5,7] := by
  refine ⟨by decide, rfl, ?_⟩
  simp [shares]

/-!
## Fold every part again

*Example 1.3.* Use the first strip. Fold each half into two matching parts. Open it out. How many equal parts do you see?

*Proof.* Each half has six squares. Three squares on each side of a new fold make six. The first half gives two parts and the second half gives two more. You see four parts, each three squares long. Run a finger along them. Three, six, nine, twelve. The four parts use the whole strip.

*Lean.* fourParts.
-/

theorem fourParts :
    3+3 = 6 ∧ 2+2 = 4 ∧ 6+3 = 9 ∧
    shares 12 3 [3,3,3,3] := by
  unfold shares
  decide

/-!
*Theorem 1.4.* Start with equal parts. If you fold every part into two equal pieces in the same way, you get twice as many parts. They are all equal and still cover the same whole.

*Proof.* Look at the first old part. Its two new pieces together cover exactly the old part. Put one new piece on each of two piles. Do the same with every old part.

Each pile gets one piece from each old part. That makes two copies of the old count. Every piece is the same size because the old parts matched and the folds matched. Open all the folds. No paper was lost or put in twice.

*Lean.* splitCounts.
-/

def halveEach (s : Nat) (xs : List Nat) :=
  xs.flatMap fun _ => [s,s]

theorem splitCounts (s : Nat) (xs : List Nat)
    (h : xs.all (fun n => n == s+s) = true) :
    (halveEach s xs).length = xs.length + xs.length ∧
    (halveEach s xs).sum = xs.sum ∧
    (halveEach s xs).all (fun n => n == s) = true := by
  induction xs with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | cons a xs ih =>
    simp only [List.all_cons,Bool.and_eq_true,
      beq_iff_eq] at h
    obtain ⟨len,sum,all⟩ := ih h.2
    have e : halveEach s (a :: xs) =
        s :: s :: halveEach s xs := rfl
    rw [e]
    simp [len,sum,all,h.1]
    omega

/-!
*Figure 1. Where should the fold go?.*

Match squares on opposite sides of each crease. Which strip would you share with a friend?

## Exercises

*Exercise 1.1.* Fold a strip eight squares long into halves. Put a dot at the crease. How many squares are on each side?

*Hint.* Try counting in from both ends at the same time.

*Solution 1.1.* Match the end squares, then the next pair. After four pairs you reach the middle. There are four squares on each side. Check with $`4+4=8`.

*Lean.* shortStrip.
-/

theorem shortStrip :
    shares 8 4 [4,4] ∧ 4+4 = 8 := by
  unfold shares
  decide

/-!
*Exercise 1.2.* A single sheet has two rows of six squares. A line runs between the rows. Name the whole. Does the line make equal shares?

*Hint.* Point to a square in the first row and find its partner below.

*Solution 1.2.* The whole is the sheet of twelve squares. Each row has six squares. Yes, the line gives two equal shares of that sheet.

*Lean.* sheetRows.
-/

theorem sheetRows :
    2*6 = 12 ∧ shares 12 6 [6,6] := by
  unfold shares
  decide

/-!
*Exercise 1.3.* Three pieces of ribbon are each four squares long. Can they cover a strip of fourteen squares from end to end without gaps?

*Hint.* Check the size of the parts and the size of the whole separately.

*Solution 1.3.* The pieces match. But $`4+4+4=12`. Two squares of the strip are still bare. Equal parts must also cover the whole you named.

*Lean.* gap.
-/

theorem gap :
    shares 12 4 [4,4,4] ∧ ¬ shares 14 4 [4,4,4] ∧
    12+2 = 14 := by
  unfold shares
  decide

/-!
*Exercise 1.4.* A strip has three equal panels. Fold each panel into halves. A friend covers the two new pieces at one end. You can still see four pieces, each three squares long. How long was the whole strip? How long was one old panel?

*Hint.* Draw the hidden pieces too. Put a loop around each pair that used to be one panel.

*Solution 1.4.* The three panels gave six pieces. Four are showing and two are hidden. Each piece has three squares, even under the cover. Six threes make eighteen squares in the whole. Each old panel held two threes, so it was six squares long. Check with three sixes.

*Lean.* hiddenPanels.
-/

theorem hiddenPanels :
    3+3 = 6 ∧ 4+2 = 6 ∧ 6*3 = 18 ∧ 3*6 = 18 ∧
    halveEach 3 [6,6,6] = [3,3,3,3,3,3] ∧
    shares 18 3 [3,3,3,3,3,3] := by
  unfold shares
  decide


/-!
# 2. One piece has a name

A tiny gold flag hangs from a kite string. Mira asks for enough paper to make another flag just like it. “Take one piece,” says her friend. Mira sees a box of scraps. Which piece should she take?

Try giving better directions. Pick a fresh strip. Show a friend how to divide it into equal parts. Then tell your friend to take one of those parts. We have a short way to write a message like that.

## Read from the bottom first

A fraction has a top number, a bar and a bottom number. Look at $`\frac{1}{5}`. The bottom number is called the denominator. It tells how many equal parts make one whole. The top number here is one. Take one of the parts. Say “one fifth.”

We call a fraction with one on top a unit fraction. A unit is a piece you can use again and again to measure. Keep an extra piece handy for trying this out. Cut a flag from scrap paper. Slide it along the strip like a little ruler. How many places will it fill?

*Example 2.1.* One whole strip has fifteen little squares. Creases divide it into five equal panels. A gold flag uses one panel. What fraction of the strip goes into the flag?

*Proof.* Start at one end and count off threes. Three, six, nine, twelve, fifteen. That gives five matching panels of three squares each. Count all five for the bottom number, even the gold one. Take one for the flag. Its share is $`\frac{1}{5}` of the strip.

*Lean.* goldFlag.
-/

def names (top bottom size whole used : Nat) :=
  0 < bottom ∧ 0 < size ∧
  bottom * size = whole ∧ top * size = used

theorem goldFlag :
    shares 15 3 [3,3,3,3,3] ∧
    names 1 5 3 15 3 ∧
    2*3 = 6 ∧ 3*3 = 9 ∧ 4*3 = 12 := by
  unfold shares names
  decide

/-!
*Example 2.2.* Can a flag three squares long also be one fourth of a strip?

*Proof.* Try a new whole. Put four copies of the flag end to end. Four threes make twelve. On a strip twelve squares long the flag takes one of four equal places. It is $`\frac{1}{4}` of this strip. Say “one fourth” or “one quarter.”

The flag stayed the same size. We changed the whole we were talking about. Keep the strip beside the flag when you tell someone the fraction.

*Lean.* newWhole.
-/

theorem newWhole :
    names 1 4 3 12 3 ∧ names 1 5 3 15 3 := by
  unfold names
  decide

/-!
## How many copies fit?

*Theorem 2.3.* Suppose matching pieces cover a whole exactly once. To name one piece as a unit fraction, put the number of pieces on the bottom.

*Proof.* Begin with an empty row. Each time you lay down another piece, you add its size to the row and one to the count. When the whole is covered, the number of pieces times the size of one piece gives the size of the whole. Taking just one copy gives exactly the piece you wanted. Those are the two checks for this fraction name.

*Lean.* rowSize, unitPiece.
-/

theorem rowSize (s : Nat) (xs : List Nat)
    (h : xs.all (fun n => n == s) = true) :
    xs.sum = xs.length * s := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    simp only [List.all_cons,Bool.and_eq_true,
      beq_iff_eq] at h
    simp [h.1,ih h.2,Nat.succ_mul,Nat.add_comm]

theorem unitPiece (w s : Nat) (xs : List Nat)
    (h : shares w s xs) :
    names 1 xs.length s w s := by
  obtain ⟨pos,ne,total,all⟩ := h
  exact ⟨List.length_pos_iff.mpr ne,pos,
    (rowSize s xs all).symm.trans total,Nat.one_mul s⟩

/-!
*Example 2.4.* A child writes zero under the bar. Could zero copies of a piece cover a strip ten squares long?

*Proof.* With zero copies the row is empty. It covers zero squares, whatever the size of the piece. Ten squares need covering. This is why a denominator must be at least one.

*Lean.* emptyRow.
-/

theorem emptyRow (s : Nat) :
    0*s = 0 ∧ 0*s ≠ 10 ∧ ¬ names 1 0 s 10 s := by
  simp [names]

/-!
*Figure 2. One gold flag.*

Count every panel in the strip. Now count the tiny squares in one panel. Which count belongs below the bar?

## Exercises

*Exercise 2.1.* Eight equal panels fill a sheet. You take one. Write the fraction and say it aloud.

*Hint.* Count the panel in your hand too.

*Solution 2.1.* The whole has eight panels. One of them is $`\frac{1}{8}` of the sheet. Say “one eighth.” Eight copies of that panel would fill all eight places.

*Lean.* eighth.
-/

theorem eighth : names 1 8 1 8 1 := by
  unfold names
  decide

/-!
*Exercise 2.2.* Find one third of a strip eighteen squares long. How many squares should you color?

*Hint.* Which number gives eighteen when you take it three times?

*Solution 2.2.* Six, twelve, eighteen. Three sixes fill the strip. Color six squares in one block. That block is $`\frac{1}{3}` of the strip.

*Lean.* third.
-/

theorem third :
    6+6 = 12 ∧ 12+6 = 18 ∧ names 1 3 6 18 6 := by
  unfold names
  decide

/-!
*Exercise 2.3.* Three creases inside a strip make four matching panels. Jo calls one panel a third. What did Jo count?

*Hint.* Slide a finger through the spaces between lines.

*Solution 2.3.* Three counts the creases. There is a panel before the first crease, two between creases and one after the last. That makes four panels. One is a fourth.

*Lean.* creaseCount.
-/

theorem creaseCount :
    1+2+1 = 4 ∧ names 1 4 1 4 1 ∧
    ¬ names 1 3 1 4 1 := by
  unfold names
  decide

/-!
*Exercise 2.4.* A printer made one little flag two squares long. The instructions say to repeat this flag to fill a row of eighteen squares. A drop of ink hides the denominator on the first flag. What number belongs there? How can you be sure there is only one choice?

*Hint.* Try counting by twos. Stop when the row is full.

*Solution 2.4.* Nine twos make eighteen. Write a nine under the one. The flag takes $`\frac{1}{9}` of the row. Eight flags reach only sixteen squares. Fewer would reach even less. Ten flags reach twenty squares. More would go even farther. Only nine flags fit exactly.

*Lean.* inkSpot.
-/

theorem inkSpot :
    names 1 9 2 18 2 ∧ 8*2 = 16 ∧ 10*2 = 20 ∧
    ∀ d : Nat, (d*2 = 18 ↔ d = 9) ∧
      (d < 8 → d*2 < 16) ∧ (10 < d → 20 < d*2) := by
  refine ⟨by unfold names; decide,rfl,rfl,?_⟩
  intro d
  omega


/-!
# 3. Which parts did you pick?

Rae lays five white tiles in a row. They are all the same size. She turns some tiles over to show their blue backs. Close your eyes while a friend does this with paper squares. Open your eyes. Can you tell someone how much of the row is blue in just two numbers?

Try looking through a paper tube. First show your partner only the blue tiles. What information is still missing? Pull the tube away and spread your hands as wide as the whole row.

## Meet the numerator

The top number of a fraction is called the numerator. It counts how many equal parts you picked. Say the top number first when you read the fraction aloud. The bottom number still tells you how many of those parts would make a whole.

*Example 3.1.* The tiles show blue, white, blue, white, blue. What fraction of the row is blue?

*Proof.* Tap every tile to find the bottom number. There are five tiles. Now tap only blue tiles. The first, third and fifth tiles give three taps. Put three above the bar and five below. Read $`\frac{3}{5}` as “three fifths.”

*Lean.* blueBacks.
-/

def selected (row : List Bool) :=
  row.count true

theorem blueBacks :
    let row := [true,false,true,false,true]
    row.length = 5 ∧ selected row = 3 ∧
    names (selected row) row.length 1 5 3 := by
  unfold names
  decide

/-!
*Example 3.2.* Sam slides the blue tiles together at the left end. Has the blue fraction changed?

*Proof.* The new row shows blue, blue, blue, white, white. Count three blue tiles and five tiles in all. The fraction is still $`\frac{3}{5}`. It is easier to put a hand over all the blue tiles now. They did not have to touch to count in the first row.

*Lean.* sideBySide.
-/

theorem sideBySide :
    let a := [true,false,true,false,true]
    let b := [true,true,true,false,false]
    selected b = selected a ∧ b.length = a.length ∧
    names (selected b) b.length 1 5 3 := by
  unfold names
  decide

/-!
## None and all

*Example 3.3.* Prepare six equal windows on a paper lantern. Before you color any, what fraction is red? What if you color every window red?

*Proof.* Count six windows both times. At first there are no red ones. Write $`\frac{0}{6}` for zero sixths. At the end there are six red ones. Write $`\frac{6}{6}` for six sixths. That is one whole set of windows. Zero belongs on top when none are red. Keep the six below to tell about the whole set.

*Lean.* lantern.
-/

theorem lantern :
    names 0 6 1 6 0 ∧ names 6 6 1 6 6 := by
  unfold names
  decide

/-!
*Theorem 3.4.* Use equal pieces that each have some size. The amount picked is zero exactly when the top number is zero. It is one whole exactly when the top and bottom numbers match.

*Proof.* An empty row has no length. Even the first piece gives some length. That settles zero.

For one whole, make two rows with their left ends together. In one row put the pieces you picked. In the other put enough copies of the same piece to make a whole. Match the pieces one by one. Equal counts give equal lengths. If one count were larger, at least one piece would stick out. So equal lengths also give equal counts.

*Lean.* noneOrAll.
-/

theorem noneOrAll (n d s w u : Nat)
    (h : names n d s w u) :
    (u = 0 ↔ n = 0) ∧ (u = w ↔ n = d) := by
  obtain ⟨_,pos,rfl,rfl⟩ := h
  constructor
  · constructor
    · intro eq
      apply Nat.eq_of_mul_eq_mul_right pos
      rw [eq,Nat.zero_mul]
    · intro e
      rw [e,Nat.zero_mul]
  · exact ⟨Nat.eq_of_mul_eq_mul_right pos,
      fun e => congrArg (· * s) e⟩

/-!
*Figure 3. Blue tiles on the move.*

Tap only the blue tiles in each row. Then tap all the tiles in one row. What stays the same?

## Exercises

*Exercise 3.1.* A kite tail has seven equal bands. Bands two and six have stars. What fraction of the bands have stars?

*Hint.* Point to the stars, then sweep your finger over the whole tail.

*Solution 3.1.* Two bands have stars. All seven bands count for the whole. The fraction is $`\frac{2}{7}`, two sevenths.

*Lean.* stars.
-/

theorem stars :
    selected [false,true,false,false,false,true,
      false] = 2 ∧ names 2 7 1 7 2 := by
  unfold names
  decide

/-!
*Exercise 3.2.* Show $`\frac{4}{6}` with six paper circles. Can you leave the two end circles white?

*Hint.* Look between the ends.

*Solution 3.2.* Make a row. Color the four middle circles. One white circle, four colored circles and one white circle give six in all. Four are colored, as requested.

*Lean.* whiteEnds.
-/

theorem whiteEnds :
    let row := [false,true,true,true,true,false]
    1+4+1 = 6 ∧
    names (selected row) row.length 1 6 4 := by
  unfold names
  decide

/-!
*Exercise 3.3.* A strip has four equal panels of three squares each. Someone colors three panels and writes $`\frac{9}{4}` for the colored part. Keep the bottom number. Fix the top.

*Hint.* Does four count panels or tiny squares?

*Solution 3.3.* Four counts panels. Three panels are colored. Write $`\frac{3}{4}`. Nine counts the tiny squares inside those three panels. Nine panels would need twenty-seven squares!

*Lean.* panelUnits.
-/

theorem panelUnits :
    names 3 4 3 12 9 ∧ 9*3 = 27 ∧
    ¬ names 9 4 3 12 9 := by
  unfold names
  decide

/-!
*Exercise 3.4.* Find my secret row of eight tiles. The two end tiles are white. Exactly five eighths of the tiles are blue. The one other white tile has exactly two blue tiles to its right. Say the colors in order.

*Hint.* Start at the right end and walk left. Pass the end white tile first.

*Solution 3.4.* The last tile is white. Just before it are the two blues on the right of the mystery tile. So the mystery white tile belongs in place five. Place one is white too. Fill places two, three and four with blue. Read from the left. White, blue, blue, blue, white, blue, blue, white. Five blues out of eight, with two after the middle white tile.

*Lean.* secretRow.
-/

theorem secretRow :
    let row := [false,true,true,true,false,
                true,true,false]
    names (selected row) row.length 1 8 5 ∧
    selected (row.drop 5) = 2 ∧
    (∀ i : Nat, i+2+1 = 8 → i = 5) := by
  refine ⟨by unfold names; decide, by decide, ?_⟩
  intro i h
  omega


/-!
# 4. Hops along a line

Tie a ribbon to a kite. Imagine an ant walking along the ribbon from the knot to the free end. When you call “Stop!” the ant freezes. How could you draw a map to tell a friend just how far the ant walked?

Would a friend with a shorter pencil still be able to use your map? Trace your line on a scrap of paper and slip it inside a book. Come back to it later. Notice which marks you need to understand your drawing.

## Pick the walk from zero to one

Draw a straight line on squared paper. Mark a start and write zero below it. Choose a spot farther right and write one below it. The distance between these marks stands for one whole ribbon. This drawing is a number line.

We will use little marks called ticks. Walk your pencil from zero to one in equal hops. Draw a tick where each hop ends. A hop is the space traveled between two neighbor ticks. Try lifting your pencil over each space as you count.

*Example 4.1.* Draw the walk from zero to one eight squares long. Take hops of two squares. How many hops make a whole? How many ticks do you see, counting the start?

*Proof.* Start at zero squares. Land at two, four, six and eight squares. Four hops take you the whole way. Your pencil touched five places including the start. One hop covers $`\frac{1}{4}` of the walk.

*Lean.* firstWalk.
-/

def ticks (hops width : Nat) :=
  (List.range (hops+1)).map (fun i => i*width)

theorem firstWalk :
    ticks 4 2 = [0,2,4,6,8] ∧
    (ticks 4 2).length = 5 ∧ names 1 4 2 8 2 := by
  unfold names
  decide

/-!
*Example 4.2.* The ant stops after three of those hops. Where do you put a red dot?

*Proof.* Touch the starting tick and say “zero.” Then say “one fourth, two fourths, three fourths” as you land. Put the dot six squares from the start. That point is $`\frac{3}{4}`. One more hop would end at one.

*Lean.* landing.
-/

theorem landing :
    names 3 4 2 8 6 ∧ 6+2 = 8 ∧
    (ticks 4 2)[3]? = some 6 := by
  unfold names
  decide

/-!
## Look for landmarks

A landmark is a place you can find quickly. On this walk, zero and one are good landmarks. You might also want a rest stop exactly halfway between them. Which of the ticks would you try? Cover the labels while you choose.

*Example 4.3.* Which tick is halfway along the same walk?

*Proof.* Try the tick after two hops. It sits four squares from the start. There are four squares left to the finish. The two distances match. The halfway tick is at $`\frac{2}{4}` of the walk. Imagine folding your drawing there to bring zero right onto one.

*Lean.* halfway.
-/

theorem halfway :
    names 2 4 2 8 4 ∧ 4+4 = 8 ∧
    (ticks 4 2)[2]? = some 4 := by
  unfold names
  decide

/-!
*Theorem 4.4.* On a walk of equal forward hops you get one more tick than hops, including the starting tick. After any number of hops your distance from the start is the hop count times the hop length.

*Proof.* Put down the first tick before you move. Every hop gives exactly one new tick farther along the line. Pair each hop with the tick where you land. The starting tick has no partner.

Before the first hop your distance is zero. Each new hop adds one more copy of the same length. Count those copies to get the distance.

*Lean.* countTicks, moveForward, walkLength.
-/

theorem countTicks (n w : Nat) :
    (ticks n w).length = n+1 := by
  simp [ticks]

theorem moveForward (i w : Nat) (hw : 0 < w) :
    (i+1)*w = i*w+w ∧ i*w < (i+1)*w := by
  rw [Nat.succ_mul]
  omega

def walk : Nat → Nat → Nat
  | 0, _ => 0
  | i+1, w => walk i w + w

theorem walkLength (i w : Nat) :
    walk i w = i*w := by
  induction i with
  | zero => simp [walk]
  | succ i ih => rw [walk,ih,Nat.succ_mul]

/-!
*Figure 4. The ant takes three hops.*

Touch zero before you start. Follow the hops to the red dot. Where would one more hop take the ant?

## Exercises

*Exercise 4.1.* Six equal hops reach one. Name the point reached after five hops from zero.

*Hint.* Count landings for the top number.

*Solution 4.1.* The whole takes six hops. Five hops take us to $`\frac{5}{6}`. The sixth hop will take us to one.

*Lean.* fiveHops.
-/

theorem fiveHops :
    names 5 6 1 6 (walk 5 1) ∧ 5+1 = 6 := by
  unfold names
  decide

/-!
*Exercise 4.2.* Count nine evenly spaced ticks from zero through one. Name the first point after zero.

*Hint.* Tap zero without taking a hop.

*Solution 4.2.* Save one tick for the start. The other eight are landing places. One hop takes you to $`\frac{1}{8}`.

*Lean.* nineTicks.
-/

theorem nineTicks :
    names 1 8 1 8 1 ∧
    ∀ n : Nat, n+1 = 9 → n = 8 := by
  refine ⟨by unfold names; decide,?_⟩
  intro n h
  omega

/-!
*Exercise 4.3.* A walk of six hops covers eighteen squares. Each hop covers three squares. Is the second landing halfway?

*Hint.* Count squares on both sides of that landing.

*Solution 4.3.* Two hops cover six squares. Twelve squares remain. Those distances differ. Take another hop. Now nine squares lie on each side. That third landing is halfway.

*Lean.* wrongMiddle.
-/

theorem wrongMiddle :
    walk 2 3 = 6 ∧ 6+12 = 18 ∧ 6 ≠ 12 ∧
    walk 3 3 = 9 ∧ 9+9 = 18 ∧ 6*3 = 18 := by
  decide

/-!
*Exercise 4.4.* Rain washed away all the ticks except two dots. The dot for $`\frac{2}{5}` is six squares to the left of the dot for $`\frac{4}{5}`. Find the hop length. Where will you put zero and one?

*Hint.* Draw the missing dot for three fifths first. Can you give it the same distance to each neighbor?

*Solution 4.4.* Two hops fit between the dots. Each hop must cover three squares, since three and three make six. For zero, go two hops left from the first dot. For one, go one hop right from the second dot. Your full walk measures fifteen squares. Check that the saved dots are six and twelve squares from zero.

*Lean.* rainyMap.
-/

theorem rainyMap :
    names 2 5 3 15 6 ∧ names 4 5 3 15 12 ∧
    12+3 = 15 ∧ 6+6 = 12 ∧ 3+3 = 6 ∧
    ticks 5 3 = [0,3,6,9,12,15] ∧
    ∀ w : Nat, w+w = 6 → w = 3 := by
  unfold names
  exact ⟨by decide,by decide,rfl,rfl,rfl,
    by decide,by omega⟩

/-!
# 5. A whole and a bit more

A roll of ribbon sits on the table. One kite tail needs a strip as long as your ruler. Someone has already cut the ribbon into thirds of that length. You pick up seven pieces.

“Wait,” says Sam. “If there are seven pieces, shouldn't the bottom number be seven?” Lay your ruler on the table. Decide which length you want to call one whole. Keep that length in mind even if you pick up a great armful of pieces.

## Keep the same whole

*Example 5.1.* How much ribbon is in seven pieces if three of them make one tail?

*Proof.* Count in thirds of a tail. Three pieces cover the ruler. Six pieces cover two rulers end to end. The seventh piece reaches another third of a ruler past the end. All seven together have length $`\frac{7}{3}` of a tail length. We can also write

$$`\frac{7}{3}=2\frac{1}{3}.`

Read the right side as “two and one third.” Point at two full groups for the two. Touch the last piece for the one third.

*Lean.* sevenThirds.
-/

def packed (n d q r : Nat) :=
  0 < d ∧ r < d ∧ n = d*q+r

theorem sevenThirds :
    names 7 3 1 3 7 ∧ 3*2 = 6 ∧
    packed 7 3 2 1 ∧ names 1 3 1 3 1 := by
  unfold names packed
  decide

/-!
A fraction with its top number at least as large as its bottom number is called an improper fraction. Nothing is wrong with it! A mixed number shows whole groups beside a fraction for the leftover pieces. Leave a little space between the whole number and the fraction.

*Example 5.2.* Is $`\frac{8}{4}` an improper fraction? Is there a piece left over when we make whole groups?

*Proof.* Eight is larger than four, so yes. Each group takes four fourths. Four pieces and four more use all eight. We have exactly two wholes and no leftover piece. Just write $`2`.

*Lean.* exactPair.
-/

theorem exactPair :
    4 < 8 ∧ 4+4 = 8 ∧ packed 8 4 2 0 := by
  unfold packed
  decide

/-!
## Pack and unpack

Try this with a handful of counters and a few cups. Tell a partner how many counters will fill a cup. Take turns packing the counters into cups and tipping them out again. Which number on your label tells a partner how to fill each cup?

*Example 5.3.* A label says $`3\frac{2}{5}` lengths of string. How many fifths do you need?

*Proof.* Open up each whole length into five fifths. Three fives give fifteen fifths. The small fraction on the label asks for two more. Count seventeen fifths in all. Write $`\frac{17}{5}`. The five still tells you about one length.

*Lean.* fifthsLabel.
-/

theorem fifthsLabel :
    3*5 = 15 ∧ 15+2 = 17 ∧ packed 17 5 3 2 ∧
    names 17 5 1 5 17 := by
  unfold packed names
  decide

/-!
*Theorem 5.4.* Agree on how many equal pieces make one whole. That count must be positive. Any pile of these pieces can be packed into whole groups with too few pieces left to make another group. The number of whole groups and the leftover count are fixed.

*Proof.* Keep filling a group whenever you have enough pieces. Every time you finish a group the pile gets smaller. You have to stop. Count the full groups and set the leftover pieces beside them.

Imagine two friends packing the same number of pieces separately. Match their full groups in pairs. If one friend had an extra group, the other would need at least a full group left over. That breaks the stopping rule. So the group counts match. Both friends used the same number of pieces in their groups. Their leftovers must match too.

*Lean.* packAll, samePacking.
-/

theorem packAll (n d : Nat) (h : 0 < d) :
    packed n d (n / d) (n % d) :=
  ⟨h,Nat.mod_lt n h,(Nat.div_add_mod n d).symm⟩

theorem samePacking (n d q r a b : Nat)
    (p : packed n d q r) (s : packed n d a b) :
    q = a ∧ r = b := by
  obtain ⟨hd,hr,e⟩ := p
  obtain ⟨_,hb,f⟩ := s
  have eq := e.symm.trans f
  have counts : q = a := by
    apply Nat.le_antisymm
    · apply Nat.le_of_not_lt
      intro bad
      have t := Nat.mul_le_mul_left d
        (show a+1 ≤ q by omega)
      rw [Nat.mul_succ] at t
      omega
    · apply Nat.le_of_not_lt
      intro bad
      have t := Nat.mul_le_mul_left d
        (show q+1 ≤ a by omega)
      rw [Nat.mul_succ] at t
      omega
  rw [counts] at eq
  exact ⟨counts,Nat.add_left_cancel eq⟩

/-!
## Workshop · The broken ruler

The first piece of a ruler has snapped off. The tick for zero went with it. The marks for one and two survived. There are six equal spaces between those marks. Draw this much of the ruler. Keep going to the right for a few more spaces. Make sure every space has the same width.

Cover the numbers with a finger. Ask a partner to show one whole unit with two fingertips. Can your partner show the same size unit somewhere else on the ruler?

*Example 5.5.* A green string starts at one and ends four spaces past two. A child reads the far end and says the string measures $`2\frac{4}{6}` units. What went wrong?

*Proof.* Each space is one sixth of a unit. The child read the position of the tip. Find the other tip too. Start a new count there. From one to two takes six spaces. Count four more. The ten spaces make one group of six with four spaces left over. The length is $`1\frac{4}{6}` units.

Imagine the lost piece of the ruler back in place. A string from zero to the same far mark would cover sixteen spaces. That is the length the child named.

*Lean.* longTip.

*Example 5.6.* Move the string two spaces to the right. Where does the far end land? How long is the string now?

*Proof.* The old end was four spaces past two. Slide it two more. It lands exactly at three. The starting end is now two spaces past one.

Run a finger along the string. Four spaces bring you to two. Six more bring you to three. That makes ten spaces again. The label at the tip changed. The length stayed the same.

*Lean.* slideString.

*Theorem 5.7.* Slide both tips of a straight string forward by the same number of ruler spaces. Keep it stretched. The number of spaces from one tip to the other stays the same.

*Proof.* Try the walk in two orders. You can walk the length of the string first and then take the extra steps for the slide. Or you can take the extra steps first and then walk the length of the string.

Both walks start on the old left mark. They take the same steps in a different order. They end on the very same new right mark. So the old number of steps still fits exactly between the two moved tips.

*Lean.* sameWalk.
-/

theorem longTip :
    6+4 = 10 ∧ 6+10 = 16 ∧
    packed 10 6 1 4 ∧ packed 16 6 2 4 ∧
    names 10 6 1 6 10 := by
  unfold packed names
  decide

theorem slideString :
    16+2 = 3*6 ∧ 6+2 = 8 ∧
    8+4 = 2*6 ∧ 4+6 = 10 ∧ 8+10 = 18 := by
  decide

theorem sameWalk (left right steps slide : Nat)
    (fit : left + steps = right) :
    (left + slide) + steps = right + slide ∧
    (right + slide) - (left + slide) = steps := by
  omega

/-!
*Figure 5. Seven pieces of ribbon.*

Cover the two complete groups with your hands. What part of one tail is still showing?

## Exercises

*Exercise 5.1.* Make eleven fourths with paper pieces. Write a mixed number.

*Hint.* Put four pieces in each full row.

*Solution 5.1.* Four and four make eight. Three more give eleven. The three pieces cannot fill another row. Write $`2\frac{3}{4}`.

*Lean.* paperRows.
-/

theorem paperRows :
    4+4 = 8 ∧ 8+3 = 11 ∧ packed 11 4 2 3 := by
  unfold packed
  decide

/-!
*Exercise 5.2.* A string measures $`1\frac{5}{6}` ruler lengths. Name its length in sixths.

*Hint.* Unpack the one.

*Solution 5.2.* One ruler gives six sixths. Five more make eleven sixths. The length is $`\frac{11}{6}` of a ruler length.

*Lean.* sixthsString.
-/

theorem sixthsString :
    packed 11 6 1 5 ∧ names 11 6 1 6 11 := by
  unfold packed names
  decide

/-!
*Exercise 5.3.* A friend packs thirteen thirds into three whole groups and leaves four pieces out. What should happen next?

*Hint.* Look at the four loose pieces.

*Solution 5.3.* Three groups hold nine thirds. The four loose thirds make another group with one third left. Write $`4\frac{1}{3}`. Now we can stop.

*Lean.* looseThirds.
-/

theorem looseThirds :
    3*3+4 = 13 ∧ ¬ packed 13 3 3 4 ∧
    3+1 = 4 ∧ packed 13 3 4 1 := by
  unfold packed
  decide

/-!
*Exercise 5.4.* A bag holds nineteen matching pieces. Rae makes three full tails and has one piece left. How many pieces make one tail? Name the length in the bag as a mixed number. Could a different number of pieces per tail fit the clues?

*Hint.* Hide the spare piece. Share the rest equally among three tails.

*Solution 5.4.* The three tails use eighteen pieces. Three sixes make eighteen. Each tail takes six pieces, so the spare piece is one sixth. The bag held $`3\frac{1}{6}` tail lengths. A smaller group size would use fewer than eighteen pieces in the three tails. A larger one would need more. Only six works.

*Lean.* tailBag.
-/

theorem tailBag :
    packed 19 6 3 1 ∧ 3*6 = 18 ∧
    ∀ d : Nat, (d*3+1 = 19 ↔ d = 6) ∧
      (d < 6 → d*3 < 18) ∧ (6 < d → 18 < d*3) := by
  refine ⟨by unfold packed; decide,rfl,?_⟩
  intro d
  omega

end S5.Pieces

/-!
# 6. A new name for the same piece
-/

namespace S5.Compare

/-!
## A pencil trick

Lena is making a paper band for a box of string. She wants to tell a friend how much of the band to paint. She sends a drawing. Her friend sends back a drawing with twice as many parts. Did her friend paint too much?

Make a band of your own. Draw a long rectangle. Run your finger from the left end to the right end. That full length is one whole. Keep both ends in sight while you work. A pencil and two colors will help.

Use one color to mark the old edges. Pick a different color for the new lines. Leave a tiny mark above the place where the paint stops. Watch that mark as you draw.

*Example 6.1.* Divide the band into three equal parts. Paint the first two blue. Now draw a line down the middle of each part to make two equal pieces. What fraction is blue?

*Proof.* Before you draw the new lines, the paint covers two of three equal parts. That is $`\frac{2}{3}`. Each third gets a new line. Count the little pieces in pairs. Two, four, six. There are six equal pieces in the band.

The two blue parts each became a pair. That gives four blue pieces. The paint reaches exactly as far as it did before.

$$`\frac{2}{3}=\frac{4}{6}`

We call these fractions equivalent. They name the same amount of one whole.

*Lean.* bluePairs.
-/

def same (a b c d : Nat) : Prop :=
  0 < b ∧ 0 < d ∧ a * d = c * b

theorem bluePairs :
    3 * 2 = 6 ∧ 2 * 2 = 4 ∧ same 2 3 4 6 := by
  unfold same
  decide

/-!
*Example 6.2.* Go back to a clean drawing of the blue thirds. This time split every third into three equal pieces. What is a third name for the blue length?

*Proof.* Each old part gives three little pieces. The whole band has three groups of three, or nine pieces. Blue covers two groups of three, or six pieces. So $`\frac{6}{9}` names the same length as $`\frac{2}{3}` and $`\frac{4}{6}`. Line up the left ends of the drawings. The blue stops at the same spot each time.

*Lean.* blueTriples.
-/

theorem blueTriples :
    3 * 3 = 9 ∧ 2 * 3 = 6 ∧
    same 2 3 6 9 ∧ same 4 6 6 9 := by
  unfold same
  decide

/-!
## Give every part the same job

*Theorem 6.3.* Split every equal part of a whole into the same number of equal pieces. Use at least one piece for each part. Multiply the top and bottom numbers of the fraction by that number. You get an equivalent fraction.

*Proof.* Think about the bottom number first. It counts how many old parts make one whole. Each gives a group of little pieces. Count those groups to get the new bottom number.

The top number counts how many old parts you marked. Each marked part gives a group of the very same size. Count these groups for the new top number. No piece moved into or out of the marked region. The pencil marks changed and the paint stayed in place.

*Lean.* splitKeeps.
-/

theorem splitKeeps (a b k : Nat)
    (whole : 0 < b) (pieces : 0 < k) :
    same a b (a * k) (b * k) := by
  refine ⟨whole, Nat.mul_pos whole pieces, ?_⟩
  ac_rfl

/-!
*Example 6.4.* A friend changes $`\frac{2}{3}` to $`\frac{2}{6}`. Did the friend follow the rule?

*Proof.* The bottom number doubled. The friend kept just two of the six little pieces. Those two fill only one old third. The full blue length needs four sixths. Two sixths and two thirds do not match.

*Lean.* missedPieces.
-/

theorem missedPieces :
    same 2 6 1 3 ∧ ¬ same 2 6 2 3 ∧
    same 4 6 2 3 := by
  unfold same
  decide

/-!
*Figure 6. The paint stops here.*

Follow the dotted line from the kite. Count the blue pieces in each strip. Did the painted length change?

## Exercises

*Exercise 6.1.* Fold a paper strip into fourths. Mark three fourths. Split each fourth in two. How many eighths did you mark?

*Hint.* Tap twice for every marked fourth.

*Solution 6.1.* Four pairs fill the strip. That gives eight pieces. Three pairs are marked. The marked part is six eighths, so $`\frac{3}{4}=\frac{6}{8}`.

*Lean.* foldedPaper.
-/

theorem foldedPaper :
    4 * 2 = 8 ∧ 3 * 2 = 6 ∧ same 3 4 6 8 := by
  unfold same
  decide

/-!
*Exercise 6.2.* A ribbon has five equal sections. Two are gold. A plan calls for fifteen equal sections on the same ribbon. How many should be gold?

*Hint.* How many little sections go in one fifth?

*Solution 6.2.* Five groups of three make fifteen. Give each old section three little ones. Two gold groups give six gold sections. Write $`\frac{2}{5}=\frac{6}{15}`.

*Lean.* goldRibbon.
-/

theorem goldRibbon (n : Nat) :
    5 * 3 = 15 ∧ 2 * 3 = 6 ∧
    (same 2 5 n 15 ↔ n = 6) := by
  unfold same
  omega

/-!
*Exercise 6.3.* A blank strip has four equal parts. Nobody has painted any of them. Split each part into three equal pieces. What are the two names for the painted amount?

*Hint.* Count the painted parts even if you have to say zero.

*Solution 6.3.* Zero fourths were painted. The new strip has twelve parts. There are still zero painted parts. Both $`\frac{0}{4}` and $`\frac{0}{12}` mean none of the strip.

*Lean.* stillBlank.
-/

theorem stillBlank :
    4 * 3 = 12 ∧ 0 * 3 = 0 ∧ same 0 4 0 12 := by
  unfold same
  decide

/-!
*Exercise 6.4.* A tag says $`\frac{3}{5}`. A second tag for the same length has twelve on top. A splash hides the bottom number. Find it. Could any other number work?

*Hint.* Imagine twelve blue pieces packed into three equal groups. How many groups do you need for one whole?

*Solution 6.4.* Three groups of four give twelve. Each fifth must hold four new pieces. All five fifths need twenty pieces. The tag says $`\frac{12}{20}`. Smaller groups would give fewer than twelve blue pieces. Bigger groups would give more. Only twenty works.

*Lean.* pieceCount, onlyTag.
-/

theorem pieceCount (k : Nat) :
    3 * 4 = 12 ∧ 5 * 4 = 20 ∧
    (k < 4 → 3 * k < 12) ∧
    (4 < k → 12 < 3 * k) := by
  omega

theorem onlyTag (d : Nat) :
    same 3 5 12 d ↔ d = 20 := by
  unfold same
  omega

/-!
# 7. Pack the little tiles

## Put a frame around a group

A row of paper tiles makes a bright border for a sign. Noor lays down twelve little tiles, all the same size. The first eight are orange. The last four are cream. She wants to describe the orange part in as few equal groups as she can.

Use a pencil to draw frames around groups of tiles. Start at the left edge. Each frame must hold the same number of tiles. The color should change at the edge of a frame. A frame with two colors would be tricky to count as orange or cream.

If you have counters, put them on a long sheet of paper. Make a small loop from a piece of yarn. Move the loop along the row to try out different ways of packing. Keep an eye on the last counter of each color. Does the loop end there or does it have to reach past?

*Example 7.1.* Draw a frame around every pair of tiles. What name does this give the orange part?

*Proof.* Count the pairs along the whole border. There are six, since six pairs make twelve tiles. The orange part takes four pairs, since four pairs make eight tiles. Read the fraction again using frames.

$$`\frac{8}{12}=\frac{4}{6}`

The orange part reaches the end of the fourth frame. Run your finger along that part. It stops at the very same tile as before.

*Lean.* tilePairs.
-/

theorem tilePairs :
    6 * 2 = 12 ∧ 4 * 2 = 8 ∧ same 8 12 4 6 := by
  unfold same
  decide

/-!
*Example 7.2.* Noor wonders whether bigger frames would work. Try four little tiles in a frame.

*Proof.* Three frames of four hold all twelve tiles. Two frames hold the eight orange tiles. Now read $`\frac{2}{3}`. You could also get there from the six pairs. Put two pairs together to make each new frame. Four orange pairs become two orange frames. Six pairs in all become three frames.

$$`\frac{8}{12}=\frac{4}{6}=\frac{2}{3}`

*Lean.* bigFrames.
-/

theorem bigFrames :
    3 * 4 = 12 ∧ 2 * 4 = 8 ∧
    2 * 2 = 4 ∧ 3 * 2 = 6 ∧
    same 8 12 2 3 ∧ same 4 6 2 3 := by
  unfold same
  decide

/-!
## When can you stop?

Dividing the top and bottom numbers by the same number greater than one, with no leftovers, is called simplifying. A fraction is in simplest form when no such number works.

Make a little sign for each row you draw. Write the group size beside the row. Write the new fraction at the end. When you show a friend how you got the answer, point to one frame first. Then sweep your hand across all the frames.

*Theorem 7.3.* If a group size fits both the top count and the bottom count exactly, you can use the counts of groups to name the same fraction. The group size must be at least one.

*Proof.* Make groups of the chosen size. There is a whole number of groups in the painted part and a whole number in the full strip. Now imagine opening each group again. Every group gives back the same number of little parts. This is exactly the splitting trick in reverse. Opening the groups keeps the fraction equal, so closing them does too.

*Lean.* regroup.
-/

theorem regroup (a b k m n : Nat)
    (whole : 0 < b) (size : 0 < k)
    (top : a = m * k) (bottom : b = n * k) :
    same a b m n := by
  subst a b
  have hn := Nat.pos_of_mul_pos_right whole
  have pair := splitKeeps m n k hn size
  exact ⟨whole, hn, pair.2.2.symm⟩

/-!
*Example 7.4.* Can Noor simplify $`\frac{2}{3}` again?

*Proof.* Think about the two orange frames. To gather them into bigger full groups, the only choice is to put the two together. Try pairs on all three frames. One frame is left over. No group size bigger than two fits the two orange frames at all. So $`\frac{2}{3}` is in simplest form.

*Lean.* noLargerGroup, twoThirdsSimple.
-/

def simple (a b : Nat) : Prop :=
  0 < b ∧ ∀ k : Nat, k ∣ a → k ∣ b → k = 1

theorem noLargerGroup (a b : Nat) (whole : 0 < b)
    (g : a.gcd b = 1) : simple a b := by
  refine ⟨whole, ?_⟩
  intro k left right
  have h := Nat.dvd_gcd left right
  rw [g] at h
  exact Nat.eq_one_of_dvd_one h

theorem twoThirdsSimple :
    3 % 2 = 1 ∧ simple 2 3 := by
  exact ⟨by decide, noLargerGroup 2 3 (by decide)
    (by decide)⟩

/-!
*Figure 7. Larger frames around the same tiles.*

Trace the frames around the orange tiles. Which row uses the fewest frames for the whole border?

## Exercises

*Exercise 7.1.* Put fifteen beads on a string. The first six are blue. Use groups of three to simplify the blue fraction.

*Hint.* Count all the groups and then just the blue groups.

*Solution 7.1.* There are five groups of three in fifteen and two groups of three in six. The blue part is $`\frac{6}{15}=\frac{2}{5}`.

*Lean.* stringBeads.
-/

theorem stringBeads :
    5 * 3 = 15 ∧ 2 * 3 = 6 ∧ same 6 15 2 5 := by
  unfold same
  decide

/-!
*Exercise 7.2.* A friend says to use groups of four to simplify $`\frac{4}{10}`. Show the leftover parts. Find a size that works.

*Hint.* Try making groups along a row of ten dots.

*Solution 7.2.* Four fits the top. Two groups of four use eight dots below and leave two. Try pairs instead. Two pairs fill the top and five pairs fill the bottom. We get $`\frac{2}{5}`.

*Lean.* leftoverDots.
-/

theorem leftoverDots :
    4 % 4 = 0 ∧ 2 * 4 = 8 ∧ 10 % 4 = 2 ∧
    2 * 2 = 4 ∧ 5 * 2 = 10 ∧ same 4 10 2 5 := by
  unfold same
  decide

/-!
*Exercise 7.3.* Simplify $`\frac{9}{9}` in one move. What does your answer mean?

*Hint.* Try one giant frame.

*Solution 7.3.* Group all nine parts together. One group is marked and one group makes the whole. We have $`\frac{1}{1}`, exactly one whole.

*Lean.* giantFrame.
-/

theorem giantFrame :
    1 * 9 = 9 ∧ same 9 9 1 1 ∧ simple 1 1 := by
  refine ⟨by decide, ?_, noLargerGroup 1 1
    (by decide) (by decide)⟩
  unfold same
  decide

/-!
*Exercise 7.4.* The first twelve tiles on a border of eighteen are gold. Find two different first moves that simplify $`\frac{12}{18}`. Finish both paths. Can one big move take you there?

*Hint.* One path starts with pairs. Try groups of three for the other.

*Solution 7.4.* Pairs give $`\frac{6}{9}`. Gather those pairs in threes to get $`\frac{2}{3}`. Groups of three first give $`\frac{4}{6}`. Pair those groups to get $`\frac{2}{3}` again. A pair of threes holds six tiles. Groups of six take twelve to two and eighteen to three in one move.

*Lean.* framePaths.
-/

theorem framePaths :
    same 12 18 6 9 ∧ same 6 9 2 3 ∧
    same 12 18 4 6 ∧ same 4 6 2 3 ∧
    2 * 3 = 6 ∧ 2 * 6 = 12 ∧ 3 * 6 = 18 ∧
    same 12 18 2 3 := by
  unfold same
  decide

/-!
# 8. More pieces or bigger pieces?

## Count pieces of one size

Two friends want to trim the same kind of paper lantern. They each start with a ribbon one yard long. One friend uses part of a ribbon for the top. The other uses part for the bottom. Who uses more?

Lay two paper strips of the same length side by side. Let each strip stand for a whole ribbon. Match the left ends. Smooth out the strips so there are no bumps. When you shade a length, start at that left edge. Watch where each color ends.

Before you begin, point to the top number of each fraction. That number is the numerator. The bottom number is the denominator. Sometimes the top numbers match. Sometimes the bottom numbers match. Circle the pair that matches before you decide which strip needs more color.

*Example 8.1.* Shade three eighths on the first strip and five eighths on the second. Which length is greater?

*Proof.* Both strips have eight equal parts. The first three shaded pieces on each strip match exactly. The second strip has two more shaded pieces past those three. It reaches farther.

$$`\frac{3}{8}<\frac{5}{8}`

Say “three eighths is less than five eighths.” Point the small end of the sign toward the smaller fraction.

*Lean.* eighthsMatch.
-/

def less (a b c d : Nat) : Prop :=
  0 < b ∧ 0 < d ∧ a * d < c * b

theorem eighthsMatch :
    3 + 2 = 5 ∧ less 3 8 5 8 := by
  unfold less
  decide

/-!
*Theorem 8.2.* With the same denominator, the fraction with the smaller numerator is smaller.

*Proof.* The denominator tells which size of piece to use. Both fractions call for pieces of that one size. Pair up the pieces, one from each strip. The smaller numerator runs out first. Each extra piece on the other strip adds some length. If both run out together, the counts are equal and the lengths tie.

Try saying the rule in your own words while pointing to the pieces. The question to ask is “How many of this size?”

*Lean.* equalTops, countPieces.
-/

theorem equalTops (a b d : Nat) (hd : 0 < d) :
    same a d b d ↔ a = b := by
  constructor
  · intro h
    exact Nat.mul_right_cancel hd h.2.2
  · intro h
    subst b
    exact ⟨hd, hd, rfl⟩

theorem countPieces (a b d : Nat) (hd : 0 < d) :
    less a d b d ↔ a < b := by
  constructor
  · intro h
    exact Nat.lt_of_mul_lt_mul_right h.2.2
  · intro h
    exact ⟨hd, hd, Nat.mul_lt_mul_of_pos_right h hd⟩

/-!
## Keep the count and change the size

*Example 8.3.* This time shade three eighths on the first strip and three fourths on the second. Which length is greater?

*Proof.* Both colors take three pieces. Look at the size of each piece. Cut one fourth in half. Each little piece is an eighth. So a fourth takes up two eighths. Three fourths cover six eighths. That is longer than the first strip’s three eighths.

$$`\frac{3}{8}<\frac{3}{4}`

The eight below the line gives the smaller pieces. We had to fit more pieces into the same whole.

*Lean.* matchingThrees.
-/

theorem matchingThrees :
    same 1 4 2 8 ∧ same 3 4 6 8 ∧
    less 3 8 6 8 ∧ less 3 8 3 4 := by
  unfold same less
  decide

/-!
*Theorem 8.4.* With the same top number greater than zero, the fraction with the bigger bottom number is smaller.

*Proof.* Lay out a whole strip. Imagine fitting more equal pieces into that same length. If each piece were as long as before, the extra pieces would stick out. Each new piece has to be shorter.

Take the same number of pieces from each strip. Match them in pairs. In every pair the piece from the strip with more cuts is shorter. You have at least one pair. So the collection of shorter pieces gives a shorter length.

*Lean.* compareSizes.
-/

theorem compareSizes (n b d : Nat)
    (hn : 0 < n) (hb : 0 < b) (hd : 0 < d) :
    less n b n d ↔ d < b := by
  constructor
  · intro h
    exact Nat.lt_of_mul_lt_mul_left h.2.2
  · intro h
    exact ⟨hb, hd, Nat.mul_lt_mul_of_pos_left h hn⟩

/-!
*Figure 8. Counts and sizes.*

Find the matching bottom numbers in the top pair of ribbons. Then look for matching top numbers in the lower pair. Which ribbon has more color each time?

## Exercises

*Exercise 8.1.* A card shows $`\frac{7}{10}`. Another shows $`\frac{4}{10}`. Read the fractions from smaller to larger. How many pieces are left after matching?

*Hint.* Put a dot above each shaded tenth that has a partner.

*Solution 8.1.* Four tenths comes first. Seven tenths comes next. After matching four pairs, the longer length has three tenths left.

*Lean.* spareTenths.
-/

theorem spareTenths :
    less 4 10 7 10 ∧ 7 - 4 = 3 := by
  unfold less
  decide

/-!
*Exercise 8.2.* Put $`\frac{2}{5}`, $`\frac{2}{9}` and $`\frac{2}{3}` in order from least to greatest.

*Hint.* Which whole needs the most equal pieces? How big will those pieces be?

*Solution 8.2.* Ninths are the smallest pieces, then fifths, then thirds. We take two each time. The order is $`\frac{2}{9}`, then $`\frac{2}{5}`, then $`\frac{2}{3}`.

*Lean.* orderedTwos.
-/

theorem orderedTwos :
    less 1 9 1 5 ∧ less 1 5 1 3 ∧
    less 2 9 2 5 ∧ less 2 5 2 3 := by
  unfold less
  decide

/-!
*Exercise 8.3.* Lee says zero fifths is longer than zero eighths because fifths are longer. What did Lee forget?

*Hint.* How many pairs of pieces can you actually compare?

*Solution 8.3.* Lee took no pieces from either strip. There is no pair to compare. The two lengths are both zero. With zero on top, every choice of a positive bottom number gives that same length.

*Lean.* noPieces.
-/

theorem noPieces (b d : Nat)
    (hb : 0 < b) (hd : 0 < d) :
    same 0 5 0 8 ∧ same 0 b 0 d := by
  unfold same
  omega

/-!
*Exercise 8.4.* A ribbon tag has three on top. The bottom number is missing. The marked length is longer than three sevenths but shorter than three fifths. Can you fix the tag? Explain why there is only one choice.

*Hint.* All three fractions have the same top. What must be true of the size of each piece?

*Solution 8.4.* To beat three sevenths, the pieces must be bigger than sevenths. So the missing number is less than seven. To stay below three fifths, the pieces must be smaller than fifths. The number is greater than five. Only six fits. The tag reads $`\frac{3}{6}`.

*Lean.* tagBetween.
-/

theorem tagBetween (d : Nat) :
    (less 3 7 3 d ∧ less 3 d 3 5) ↔ d = 6 := by
  unfold less
  omega

/-!
# 9. Flags at half and one

## A ribbon with two flags

Pin a ribbon along the front of a workbench. Put a little flag at its right end to mark one whole. Fold the ribbon so its ends meet. Open it and put another flag at the fold. That is the halfway flag.

We call a familiar mark that helps us judge other amounts a benchmark. Half and one make useful benchmarks. Keep extra space past the flag for one whole. You may need it for a long piece.

Play a guessing game with a friend. Ask your friend to point to a spot along the bench. Say which flags you would pass on the way to that spot from the left end. Take turns. Remember to say when you land exactly on a flag.

*Example 9.1.* Draw a strip as long as the ribbon. Mark seven equal parts. Where are $`\frac{3}{7}` and $`\frac{4}{7}` compared with the halfway flag?

*Proof.* Try two copies of the shorter length. Three sevenths and another three sevenths cover six pieces. They leave one piece of the whole strip bare. So three sevenths stops short of halfway.

Now try two copies of four sevenths, laid end to end. You need eight pieces. The last piece sticks out past the whole strip. Four sevenths reaches past halfway. The halfway flag sits inside the fourth piece.

*Lean.* sevenParts.
-/

theorem sevenParts :
    3 + 3 = 6 ∧ 7 - 6 = 1 ∧
    4 + 4 = 8 ∧ 8 - 7 = 1 ∧
    less 3 7 1 2 ∧ less 1 2 4 7 := by
  unfold less
  decide

/-!
## A test with two copies

*Theorem 9.2.* Double the numerator and compare it with the denominator. A smaller double means the fraction is below half. An equal double means exactly half. A bigger double means above half.

*Proof.* Take two copies of the marked length. Push the left end of the second copy against the right end of the first. The two copies together use twice as many pieces. The denominator tells how many of these pieces fill one whole.

Two half lengths fit the whole exactly. If your two matching copies fall short, each copy is shorter than a half. If they fit exactly, each is half. If they stick out, each is longer than a half.

*Lean.* doubleTest.
-/

theorem doubleTest (a b : Nat) (hb : 0 < b) :
    (less a b 1 2 ↔ a + a < b) ∧
    (same a b 1 2 ↔ a + a = b) ∧
    (less 1 2 a b ↔ b < a + a) := by
  unfold less same
  omega

/-!
*Example 9.3.* A drawer has three labels. They say $`\frac{5}{12}`, $`\frac{6}{12}` and $`\frac{7}{12}`. Sort them into below half, exactly half and above half.

*Proof.* Five and five make ten. That falls short of twelve. Six and six make twelve, just right. Seven and seven make fourteen, more than twelve. Put five twelfths below half, six twelfths at half and seven twelfths above half.

*Lean.* drawerLabels.
-/

theorem drawerLabels :
    5 + 5 = 10 ∧ 6 + 6 = 12 ∧ 7 + 7 = 14 ∧
    less 5 12 1 2 ∧ same 6 12 1 2 ∧
    less 1 2 7 12 := by
  unfold less same
  decide

/-!
## The flag for one whole

*Theorem 9.4.* Compare the numerator itself with the denominator. A smaller top means less than one. Equal numbers mean one. A larger top means more than one.

*Proof.* The bottom number tells how many pieces make the whole. The top number tells how many you have. If you have too few, you stop before the flag. Just enough takes you right to the flag. With extra pieces you keep going past it. Keep using pieces of the same size when you go beyond the first whole.

*Lean.* wholeTest.
-/

theorem wholeTest (a b : Nat) (hb : 0 < b) :
    (less a b 1 1 ↔ a < b) ∧
    (same a b 1 1 ↔ a = b) ∧
    (less 1 1 a b ↔ b < a) := by
  unfold less same
  omega

/-!
*Figure 9. The flag inside a piece.*

Find half on the strip of sevenths. Look at each pair of copies below it. Does the pair reach the flag for one whole?

## Exercises

*Exercise 9.1.* A strip needs color on at least half its length. You have painted eight fifteenths. Is that enough?

*Hint.* Would two copies of the paint cover a whole strip?

*Solution 9.1.* Eight and eight make sixteen. A whole needs fifteen pieces. Eight fifteenths is more than half, so you have enough.

*Lean.* enoughPaint.
-/

theorem enoughPaint :
    8 + 8 = 16 ∧ 15 < 16 ∧ less 1 2 8 15 := by
  unfold less
  decide

/-!
*Exercise 9.2.* Draw a dot for eleven ninths. How many ninths past the flag for one whole should it go?

*Hint.* Count the ninths it takes to get to the flag first.

*Solution 9.2.* Nine ninths take you to one whole. Eleven pieces give two more than nine. Put the dot two ninths past the flag.

*Lean.* pastOne.
-/

theorem pastOne :
    same 9 9 1 1 ∧ less 1 1 11 9 ∧
    9 + 2 = 11 ∧ 11 - 9 = 2 := by
  unfold same less
  decide

/-!
*Exercise 9.3.* Which is greater, $`\frac{4}{9}` or $`\frac{5}{8}`? Try using just the halfway flag.

*Hint.* Double each top. Compare each double with its own bottom number.

*Solution 9.3.* Four and four make eight, less than nine. Five and five make ten, more than eight. Four ninths ends before the flag and five eighths ends past it. Five eighths is greater.

*Lean.* oppositeSides.
-/

theorem oppositeSides :
    4 + 4 = 8 ∧ 8 < 9 ∧ 5 + 5 = 10 ∧ 8 < 10 ∧
    less 4 9 1 2 ∧ less 1 2 5 8 ∧
    less 4 9 5 8 := by
  unfold less
  decide

/-!
*Exercise 9.4.* A strip has equal parts. The fourth part ends before halfway. The fifth part ends after halfway. Neither edge touches the flag. How many equal parts are in the whole strip?

*Hint.* Try two copies of the first four parts. Then try two copies of the first five. What do the two tests tell you?

*Solution 9.4.* Twice four makes eight. That must be too few to fill the strip. Twice five makes ten. That must be too many. The only whole number between eight and ten is nine. With nine equal parts, the flag is inside the fifth part, right where we need it.

*Lean.* hiddenParts.
-/

theorem hiddenParts (d : Nat) :
    (less 4 d 1 2 ∧ less 1 2 5 d) ↔ d = 9 := by
  unfold less
  omega

/-!
# 10. A grid for everyone

## Two drawings of one sheet

Mari and Bo each make a drawing of a sheet of colored paper. Mari marks two thirds of the sheet for a pattern. Bo marks three fourths. They want to know which pattern needs more paper. Their sheets are the same size, but their lines go in different directions.

Draw two matching rectangles on squared paper. Make each one three squares across and four squares down. Try using the lines across the paper and the lines down the paper to tell two different stories.

For a second way to play, draw both rectangles on the same piece of paper. Use two matching pieces of tracing paper. Copy one rectangle onto each. When you finish coloring, lay one tracing over the other. Which boxes show both colors? Which boxes show just one color? Try counting each color on its own before you lift the top tracing.

*Example 10.1.* On one rectangle shade two whole columns. On the other shade three whole rows. Which uses more paper?

*Proof.* Each column holds four squares. Two columns hold eight. Each row holds three squares. Three rows hold nine. The whole rectangle has twelve equal squares either way.

$$`\frac{2}{3}=\frac{8}{12} \qquad \frac{3}{4}=\frac{9}{12}`

Bo needs nine squares and Mari needs eight. Bo’s pattern takes more paper. We found a common denominator, a bottom number both fractions can use.

*Lean.* twoDrawings.
-/

theorem twoDrawings :
    3 * 4 = 12 ∧ 2 * 4 = 8 ∧ 3 * 3 = 9 ∧
    same 2 3 8 12 ∧ same 3 4 9 12 ∧
    less 8 12 9 12 ∧ less 2 3 3 4 := by
  unfold same less
  decide

/-!
## How to choose lines

*Theorem 10.2.* You can always use the product of two denominators as a common denominator. Compare the new top numbers to decide which fraction is smaller.

*Proof.* Make a grid with as many columns as the first bottom number and as many rows as the second. Count the little boxes in the whole grid. Each column holds one box for every row. Multiply the number of columns by the number of rows to get the full count.

For the first fraction, each column is split into as many boxes as there are rows. For the second, each row is split into as many boxes as there are columns. Use more copies of the grid if you need more than a whole. Both counts now use boxes of the same size. The smaller count covers less paper.

*Lean.* gridNames, gridOrder.
-/

theorem gridNames (a b c d : Nat)
    (hb : 0 < b) (hd : 0 < d) :
    same a b (a * d) (b * d) ∧
    same c d (c * b) (b * d) := by
  have other := splitKeeps c d b hd hb
  rw [Nat.mul_comm d b] at other
  exact ⟨splitKeeps a b d hb hd, other⟩

theorem gridOrder (a b c d : Nat)
    (hb : 0 < b) (hd : 0 < d) :
    less a b c d ↔
      less (a * d) (b * d) (c * b) (b * d) := by
  rw [countPieces _ _ _ (Nat.mul_pos hb hd)]
  simp [less, hb, hd]

/-!
*Example 10.3.* Put $`\frac{5}{8}`, $`\frac{2}{3}` and $`\frac{3}{4}` in order. Try a strip of 24 boxes.

*Proof.* One eighth fills three boxes. Five eighths fill fifteen. Each third fills eight boxes. Two thirds fill sixteen. Each fourth fills six boxes. Three fourths fill eighteen. Read the counts from smallest to biggest.

$$`\frac{5}{8}<\frac{2}{3}<\frac{3}{4}`

Check that each group size works for a whole strip. Eight groups of three, three groups of eight and four groups of six all fill 24 boxes.

*Lean.* gridOfTwentyFour.
-/

theorem gridOfTwentyFour :
    8 * 3 = 24 ∧ 3 * 8 = 24 ∧ 4 * 6 = 24 ∧
    same 5 8 15 24 ∧ same 2 3 16 24 ∧
    same 3 4 18 24 ∧ 15 < 16 ∧ 16 < 18 ∧
    less 5 8 2 3 ∧ less 2 3 3 4 := by
  unfold same less
  decide

/-!
## A place between neighbors

*Theorem 10.4.* Between two neighboring marks on a fraction strip you can always put another fraction by splitting each piece in half.

*Proof.* Start at the left mark of the chosen gap. After the split, count two little pieces for every old piece you passed. Take one little step. The right mark takes two little steps to reach. Your new mark is past the first mark and still short of the next one. The whole now has twice as many pieces.

*Lean.* newMark.
-/

theorem newMark (a b : Nat) (hb : 0 < b) :
    less a b (a + a + 1) (b + b) ∧
    less (a + a + 1) (b + b) (a + 1) b := by
  unfold less
  simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul]
  omega

/-!
## Workshop · A very narrow gate

Two flags are set at $`\frac{2}{5}` and $`\frac{3}{7}` of a strip. A little paper kite can land only on a mark of your ruler. You get to choose how many equal spaces the ruler has. A landing on a flag does not count. You must land strictly between them.

*Example 10.5.* Could a ruler with 35 equal spaces get the kite through the gate?

*Proof.* A fifth is seven of these spaces. The left flag is at fourteen. A seventh is five spaces. The right flag is at fifteen. The flags sit on neighboring marks. The kite cannot land between them using this ruler.

*Lean.* narrowGap.

*Example 10.6.* Try a ruler with just twelve equal spaces. Can it work even though it has fewer marks?

*Proof.* Try the fifth mark. To compare $`\frac{5}{12}` with $`\frac{2}{5}`, use sixtieths. The kite reaches 25 and the flag reaches 24. The kite is past the first flag.

Now compare $`\frac{5}{12}` with $`\frac{3}{7}` using 84 tiny spaces. The kite reaches 35 and the second flag reaches 36. The kite is still before that flag. It made it through!

*Lean.* fifthLanding.

*Theorem 10.7.* Twelve is the smallest number of equal spaces that can work for this gate.

*Proof.* Here is a trick for a patient pair of explorers. Call the number of spaces $`d` and the landing mark $`n`. Make two drawings.

On the first drawing use five little boxes in every ruler space. The kite reaches box $`5n`. The left flag reaches box $`2d`. Call the gap between them the first gap. It is at least one box.

On the second drawing use seven little boxes per space. The right flag reaches box $`3d`. The kite reaches box $`7n`. The second gap is also at least one box.

Make seven copies of the first gap count and five copies of the second. Count boxes as numbers on paper, since the two drawings use different sizes of box. In these copies the two kite counts both become $`35n`. The two flag counts become $`14d` and $`15d`.

The first set of gaps runs from $`14d` to $`35n`. The second set continues from $`35n` to $`15d`. Put them together on one counting line. Their total is exactly $`d`. There are twelve positive gap counts in the sum, so $`d` must be at least twelve. Our fifth mark on the ruler of twelve shows this can be done.

*Lean.* gapsMeet, smallestRuler.
-/

theorem narrowGap :
    same 2 5 14 35 ∧ same 3 7 15 35 ∧
    ∀ n : Nat, ¬ (14 < n ∧ n < 15) := by
  unfold same
  refine ⟨by decide, by decide, ?_⟩
  omega

theorem fifthLanding :
    less 2 5 5 12 ∧ less 5 12 3 7 ∧
    2*12 = 24 ∧ 5*5 = 25 ∧
    5*7 = 35 ∧ 3*12 = 36 := by
  unfold less
  decide

theorem gapsMeet (n d : Nat)
    (lo : less 2 5 n d) (hi : less n d 3 7) :
    1 ≤ 5*n-2*d ∧ 1 ≤ 3*d-7*n ∧
    7*(5*n-2*d) + 5*(3*d-7*n) = d := by
  unfold less at lo hi
  omega

theorem smallestRuler (n d : Nat)
    (lo : less 2 5 n d) (hi : less n d 3 7) :
    12 ≤ d := by
  obtain ⟨u,v,h⟩ := gapsMeet n d lo hi
  omega

/-!
*Figure 10. Two ways to shade the grid.*

Count the blue boxes by columns and the green ones by rows. Which color covers more paper?

## Exercises

*Exercise 10.1.* Compare $`\frac{3}{5}` and $`\frac{2}{3}`. Use a grid of fifteen boxes.

*Hint.* Try five columns and three rows.

*Solution 10.1.* Three columns take nine boxes. Two rows take ten. Nine is less than ten. Three fifths is smaller than two thirds.

*Lean.* fifteenBoxes.
-/

theorem fifteenBoxes :
    same 3 5 9 15 ∧ same 2 3 10 15 ∧
    9 < 10 ∧ less 3 5 2 3 := by
  unfold same less
  decide

/-!
*Exercise 10.2.* Does a grid for $`\frac{2}{3}` and $`\frac{4}{6}` have to use eighteen boxes? Find a smaller choice.

*Hint.* Can you keep one of the two names?

*Solution 10.2.* Three times six gives eighteen. Six boxes work too. Make each third into two sixths. Both lengths cover four of the six boxes, so they tie.

*Lean.* smallerGrid.
-/

theorem smallerGrid :
    3 * 6 = 18 ∧ 6 < 18 ∧
    2 * 2 = 4 ∧ same 2 3 4 6 := by
  unfold same
  decide

/-!
*Exercise 10.3.* Find a fraction between $`\frac{2}{5}` and $`\frac{1}{2}`.

*Hint.* Try tenths first. If there is no free mark, make smaller steps.

*Solution 10.3.* Two fifths is four tenths. One half is five tenths. Split each tenth in two. The marks are now $`\frac{8}{20}` and $`\frac{10}{20}`. Nine twentieths fits between them.

*Lean.* middleStep.
-/

theorem middleStep :
    same 2 5 4 10 ∧ same 1 2 5 10 ∧
    same 4 10 8 20 ∧ same 5 10 10 20 ∧
    less 2 5 9 20 ∧ less 9 20 1 2 := by
  unfold same less
  decide

/-!
*Exercise 10.4.* Mari and Bo have a strip of 24 boxes. A third pattern covers more than two thirds of it and less than three fourths. Only full boxes can be painted. How many boxes does the pattern cover? Would the same game work with twelve boxes?

*Hint.* Find the two end counts for each strip. Leave both ends out.

*Solution 10.4.* On the long strip the ends are sixteen and eighteen. Only seventeen fits, giving $`\frac{17}{24}`. On the short strip the ends are eight and nine. There is no whole box count between those neighbors. The game needs smaller pieces.

*Lean.* oneChoice.
-/

theorem oneChoice (n : Nat) :
    ((less 2 3 n 24 ∧ less n 24 3 4) ↔ n = 17) ∧
    ¬ (less 2 3 n 12 ∧ less n 12 3 4) := by
  unfold less
  omega

end S5.Compare

/-!
# 11. Join pieces of the same size
-/

namespace S5.Joins

/-!
Lay a ribbon along the edge of your desk. Call its length one strip. Make a paper copy of that strip. Fold the copy in half, then in half again, then once more. Open it out. Run your finger along the creases.

We are going to make a kite tail from two colors of ribbon. Use the same paper strip to measure both colors. Put the ends together without letting the ribbons overlap.

Ask a friend to point to one whole strip before you begin. Take turns naming the pieces you see. When your friend gives a count, ask “A count of what?” Listen for a word like eighths or fifths in the answer.

## Count the eighths

*Example 11.1.* A red ribbon measures $`\frac{3}{8}` of a strip. A blue ribbon measures $`\frac{2}{8}` of a strip. Together they make $`\frac{5}{8}` of a strip.

*Proof.* Use a strip marked in eight equal spaces. Start at the left end. Cover three spaces with red. Start the blue ribbon where the red one stops. Cover two more spaces.

Point to each covered space as you count. One eighth, two eighths, three eighths, four eighths, five eighths. The colors have changed along the way. The size of a space has stayed the same.

$$`\frac{3}{8}+\frac{2}{8}=\frac{5}{8}`

*Lean.* tailColors.
-/

structure Piece where
  top : Nat
  bottom : Nat
  positive : 0 < bottom

def part (n d : Nat) (h : 0 < d := by decide) :
    Piece := ⟨n,d,h⟩

abbrev Same (x y : Piece) : Prop :=
  x.top * y.bottom = y.top * x.bottom

def join (x y : Piece) : Piece :=
  ⟨x.top*y.bottom + y.top*x.bottom,
    x.bottom*y.bottom,
    Nat.mul_pos x.positive y.positive⟩

abbrev Adds (x y total : Piece) : Prop :=
  Same (join x y) total

theorem tailColors :
    3+2 = 5 ∧ Adds (part 3 8) (part 2 8) (part 5 8) := by
  decide +kernel

/-!
*Theorem 11.2.* When two fractions of the same whole have the same denominator, add their numerators and keep the denominator.

*Proof.* Think of the denominator as the name of the pieces. It tells how many equal pieces make one whole. The numerator counts how many of those pieces you have.

Put the two rows of pieces end to end. You have all the pieces in the first row and all the pieces in the second. Add those counts. You have neither cut nor stretched a piece, so it still takes the same number of them to make a whole. Keep that number on the bottom.

*Lean.* likeParts.
-/

theorem likeParts (a b c d : Nat) (h : 0 < d) :
    Adds (part a d h) (part b d h) (part c d h) ↔
      a+b = c := by
  change (a*d + b*d)*d = c*(d*d) ↔ _
  rw [← Nat.add_mul, Nat.mul_assoc]
  constructor
  · intro e
    exact Nat.eq_of_mul_eq_mul_right (Nat.mul_pos h h) e
  · intro e
    rw [e]

/-!
## Check the name of the pieces

*Example 11.3.* Jo adds both bottom numbers in the ribbon problem and gets $`\frac{5}{16}`. That would give a tail that is too short.

*Proof.* Cut each eighth in half. Each old space now holds two sixteenths. Our five eighths cover ten of these new spaces. Jo's answer covers only five. To write the true length in sixteenths we would need $`\frac{10}{16}`.

*Lean.* shorterTail.
-/

theorem shorterTail :
    Same (part 5 8) (part 10 16) ∧
    5 < 10 ∧ ¬ Adds (part 3 8) (part 2 8)
      (part 5 16) := by
  decide +kernel

/-!
*Example 11.4.* A tail can be longer than one strip. Join $`\frac{4}{5}` of a strip to $`\frac{3}{5}` of a strip.

*Proof.* Count seven fifths. Line up five of them along a whole strip. Two fifths stick out beyond the end. We can write the sum as a fraction or as a mixed number.

$$`\frac{4}{5}+\frac{3}{5}=\frac{7}{5}=1\frac{2}{5}`

*Lean.* longTail.
-/

def mixed (whole n d : Nat) (h : 0 < d := by decide) :
    Piece := part (whole*d+n) d h

theorem longTail :
    Adds (part 4 5) (part 3 5) (part 7 5) ∧
    Same (part 7 5) (mixed 1 2 5) := by
  decide +kernel

/-!
*Figure 11. A ribbon in two colors.*

Find the gold pin where the colors meet. How many eighths lie on each side of the pin before the color runs out?

## Exercises

*Exercise 11.1.* Lin uses $`\frac{5}{12}` of a sheet of gold paper for stars and $`\frac{4}{12}` for moons. How much of the sheet does she use? Give two names for the answer.

*Hint.* Try circling the twelfths in groups of three.

*Solution 11.1.* Five twelfths and four twelfths make nine twelfths. Three twelfths make one quarter. Lin used three such groups. That is $`\frac{9}{12}` or $`\frac{3}{4}` of the sheet.

*Lean.* goldPaper.
-/

theorem goldPaper :
    Adds (part 5 12) (part 4 12) (part 9 12) ∧
    Same (part 3 12) (part 1 4) ∧
    Same (part 9 12) (part 3 4) := by
  decide +kernel

/-!
*Exercise 11.2.* A ribbon is cut into ten equal pieces. You tie two pieces to one kite, three to another and five to a third. Have you used the whole ribbon?

*Hint.* Count the tenths on the first two kites together.

*Solution 11.2.* The first two kites have five tenths. Add the five tenths on the last kite. Ten tenths make one whole ribbon.

*Lean.* threeKites.
-/

theorem threeKites :
    Adds (part 2 10) (part 3 10) (part 5 10) ∧
    Adds (part 5 10) (part 5 10) (part 1 1) := by
  decide +kernel

/-!
*Exercise 11.3.* A small sheet is four squares wide. A large one is eight squares wide. Take half the width of each. Do the two widths together reach across the large sheet?

*Hint.* Count squares of the same size on both sheets.

*Solution 11.3.* Half of four squares is two. Half of eight is four. Together they reach six squares, only $`\frac{6}{8}` of the large width. The two halves came from different wholes.

*Lean.* differentSheets.
-/

theorem differentSheets :
    2*2 = 4 ∧ 2*4 = 8 ∧ 2+4 < 8 ∧
    Adds (part 2 8) (part 4 8) (part 6 8) := by
  decide +kernel

/-!
*Exercise 11.4.* Two mystery ribbons together measure $`\frac{9}{10}` of a strip. The longer one has three more tenths than the shorter one. Find both lengths.

*Hint.* Cover the three extra tenths with your hand. What is special about the lengths you still see?

*Solution 11.4.* Six tenths show. The two visible lengths match, so each is three tenths. Uncover the extra three on the longer ribbon. The lengths are $`\frac{3}{10}` and $`\frac{6}{10}`. Check both clues. They add to nine tenths and differ by three tenths.

*Lean.* mysteryRibbons.
-/

theorem mysteryRibbons :
    Adds (part 3 10) (part 6 10) (part 9 10) ∧
    ∀ a b : Nat, a+b = 9 → b = a+3 →
      a = 3 ∧ b = 6 := by
  refine ⟨by decide,?_⟩
  intro a b t h
  omega

/-!
# 12. What is missing from the panel?

A team is making a paper panel for the front of a kite. They want to test the colors before they glue anything down. They put small paper tiles on a flat pattern and move them around.

Try it with a rectangle drawn on squared paper. Cover some squares with little scraps. You can take off a scrap to try another color, or look for the part that still needs covering. Keep the whole pattern in view.

## Lift off a few pieces

*Example 12.1.* Blue tiles cover $`\frac{7}{10}` of a panel. Sam lifts off tiles covering $`\frac{2}{10}` of the panel. Blue now covers half the panel.

*Proof.* Mark the panel in ten equal parts. Color seven blue. Cross out two of the blue parts, leaving five blue parts. The panel still has ten equal parts, so the blue area is five tenths.

$$`\frac{7}{10}-\frac{2}{10}=\frac{5}{10}=\frac{1}{2}`

Check by putting the two parts back. Two tenths and five tenths make the seven tenths we started with.

*Lean.* blueTiles.
-/

abbrev Leaves (start taken rest : Piece) : Prop :=
  Adds taken rest start

theorem blueTiles :
    7-2 = 5 ∧
    Leaves (part 7 10) (part 2 10) (part 5 10) ∧
    Same (part 5 10) (part 1 2) ∧
    Adds (part 2 10) (part 5 10) (part 7 10) := by
  decide +kernel

/-!
*Theorem 12.2.* To subtract fractions with the same denominator, subtract the numerators and keep the denominator. Take away only as much as you have.

*Proof.* Count the pieces you started with. Each piece you lift off lowers that count by one. The pieces you leave behind keep their old size. So you can use the same name for them.

How do you know the count is right? Add the pieces you lifted off to the pieces left on the panel. Their counts must add up to the starting count. There is only one number of pieces that does this.

*Lean.* takeLike.
-/

theorem takeLike (a b d : Nat) (h : 0 < d)
    (enough : b ≤ a) :
    Leaves (part a d h) (part b d h)
      (part (a-b) d h) ∧
    ∀ r, Leaves (part a d h) (part b d h)
      (part r d h) → r = a-b := by
  constructor
  · apply (likeParts _ _ _ _ h).mpr
    omega
  · intro r e
    have u := (likeParts b r a d h).mp e
    omega

/-!
## Finish one whole

*Example 12.3.* Another kite panel has twelve equal squares. Seven are covered in green paper. How much of the panel is still bare?

*Proof.* Imagine filling a row of four squares, then three squares in the next row. One square in that row is still bare. All four in the last row are bare. That makes five bare squares.

We can also start with the whole panel and take away the green part.

$$`1-\frac{7}{12}=\frac{12}{12}-\frac{7}{12}=\frac{5}{12}`

Check that the seven covered squares and five bare ones make twelve.

*Lean.* greenPanel.
-/

theorem greenPanel :
    4+3 = 7 ∧ (4-3)+4 = 5 ∧
    Same (part 1 1) (part 12 12) ∧
    Leaves (part 1 1) (part 7 12) (part 5 12) ∧
    7+5 = 12 := by
  decide +kernel

/-!
The part you need to finish one whole is called the complement. We can ask for the complement of a covered part, a length of ribbon or even part of an hour.

*Theorem 12.4.* When a fraction is at most one whole, find its complement by counting from the numerator up to the denominator. Keep the same denominator.

*Proof.* Imagine the whole cut into as many pieces as the denominator says. Start at the number of pieces already used. Touch each unused piece once as you count up to the whole. The number of touches is the missing count. Put the used and unused pieces together. They fill exactly one whole.

*Lean.* fillWhole.
-/

theorem fillWhole (n d : Nat) (h : 0 < d)
    (fits : n ≤ d) :
    Same (part d d h) (part 1 1) ∧
    Adds (part n d h) (part (d-n) d h)
      (part 1 1) := by
  have a := Nat.add_sub_of_le fits
  change d*1 = 1*d ∧ (n*d+(d-n)*d)*1 = 1*(d*d)
  rw [← Nat.add_mul, a]
  simp

/-!
*Figure 12. Five empty spaces.*

Count the green squares. Can you count the empty spaces using a full row and one more square? What fraction of the panel do they make?

## Exercises

*Exercise 12.1.* A ribbon measures $`\frac{7}{8}` of a yard. Cut off $`\frac{3}{8}` of a yard. How much remains? Give the short name too.

*Hint.* Count the eighths. Can you match the part left to half a yard?

*Solution 12.1.* Seven eighths take away three eighths leaves four eighths. Four out of eight equal parts make a half. You have half a yard.

*Lean.* yardLeft.
-/

theorem yardLeft :
    Leaves (part 7 8) (part 3 8) (part 4 8) ∧
    Same (part 4 8) (part 1 2) := by
  decide +kernel

/-!
*Exercise 12.2.* Mia paints $`\frac{5}{9}` of a sign. Ben paints the rest. Who paints more, and by how much?

*Hint.* First find the complement. Then compare the two amounts.

*Solution 12.2.* Count up from five to nine. Ben paints four ninths. Mia paints one ninth more because five ninths minus four ninths leaves one ninth.

*Lean.* signPainters.
-/

theorem signPainters :
    Adds (part 5 9) (part 4 9) (part 1 1) ∧
    Leaves (part 5 9) (part 4 9) (part 1 9) := by
  decide +kernel

/-!
*Exercise 12.3.* Which fraction completes both sentences?

$$`\frac{8}{11}-\square=\frac{3}{11} \qquad \square+\frac{6}{11}=1`

*Hint.* Test your answer in both places.

*Solution 12.3.* Eight elevenths minus three elevenths gives five elevenths for the missing part. Try it. Taking five from eight leaves three. Adding five and six gives eleven elevenths, one whole.

*Lean.* twoWindows.
-/

theorem twoWindows :
    Leaves (part 8 11) (part 5 11) (part 3 11) ∧
    Adds (part 5 11) (part 6 11) (part 1 1) := by
  decide +kernel

/-!
*Exercise 12.4.* A panel has sixteen equal tiles. After one more tile is covered, the covered and bare parts will match. What fraction is covered now? What fraction is bare now?

*Hint.* Work backward from two equal parts. What happens to the bare side when you undo the last move?

*Solution 12.4.* After the move there will be eight tiles of each kind. Undo it. Take one from the covered count and give one back to the bare count. Now $`\frac{7}{16}` is covered and $`\frac{9}{16}` is bare. Check that they make a whole and that covering one more ties the counts.

*Lean.* lastTile.
-/

theorem lastTile :
    Adds (part 7 16) (part 9 16) (part 1 1) ∧
    7+1 = 9-1 ∧
    ∀ c b : Nat, c+b = 16 → c+1 = b-1 →
      c = 7 ∧ b = 9 := by
  refine ⟨by decide,rfl,?_⟩
  intro c b total tie
  omega

/-!
# 13. Find a size that fits both

Hold up a half sheet of paper and a third of another sheet just like it. Trace both shapes. Could you cover the two shapes with tiles of one size? Try to find a size that will also cover the whole sheet without any gaps.

A useful way to start is to fold one sheet in two directions. Let the folds go across the paper one way for the first fraction and the other way for the second.

## A grid for halves and thirds

*Example 13.1.* A kite maker needs half a sheet of yellow paper and a third of a sheet of blue paper. Together these use $`\frac{5}{6}` of a sheet.

*Proof.* Fold a sheet into two equal rows. Open it and fold it into three equal columns. Open it again. There are six equal rectangles.

One row makes a half. It holds three rectangles. One column makes a third. It holds two rectangles. Trace the row on yellow paper and the column on blue paper. Cut them into the little rectangles. Put the yellow and blue pieces side by side so none overlap.

$$`\frac{1}{2}+\frac{1}{3} =\frac{3}{6}+\frac{2}{6}=\frac{5}{6}`

*Lean.* paperGrid.
-/

theorem paperGrid :
    2*3 = 6 ∧ Same (part 1 2) (part 3 6) ∧
    Same (part 1 3) (part 2 6) ∧
    Adds (part 1 2) (part 1 3) (part 5 6) := by
  decide +kernel

/-!
*Theorem 13.2.* You can always give two fractions a common denominator by multiplying their denominators. Change the count of pieces to match the new size. Then add the counts.

*Proof.* Cut the first whole into rows using its denominator. Cut the second whole, just as big, into columns using its denominator. Draw both sets of lines on each whole.

Every row now has as many little pieces as there are columns. Every column has as many little pieces as there are rows. So the new counts come from multiplying the old counts by the number of pieces in each row or column.

Both grids have the same number of little pieces in a whole. Add the two new counts and use that number of pieces in a whole as the denominator.

*Lean.* rowPieces, columnPieces, gridAddition.
-/

theorem rowPieces (a m n : Nat)
    (h : 0 < m) (k : 0 < n) :
    Same (part a m h)
      (part (a*n) (m*n) (Nat.mul_pos h k)) := by
  change a*(m*n) = a*n*m
  rw [Nat.mul_comm m n, Nat.mul_assoc]

theorem columnPieces (b m n : Nat)
    (h : 0 < m) (k : 0 < n) :
    Same (part b n k)
      (part (b*m) (m*n) (Nat.mul_pos h k)) := by
  change b*(m*n) = b*m*n
  rw [Nat.mul_assoc]

theorem gridAddition (a b m n : Nat)
    (h : 0 < m) (k : 0 < n) :
    Adds (part a m h) (part b n k)
      (part (a*n + b*m) (m*n) (Nat.mul_pos h k)) ∧
    Adds (part (a*n) (m*n) (Nat.mul_pos h k))
      (part (b*m) (m*n) (Nat.mul_pos h k))
      (part (a*n + b*m) (m*n) (Nat.mul_pos h k)) :=
  ⟨rfl,(likeParts _ _ _ _ (Nat.mul_pos h k)).mpr rfl⟩

/-!
A common denominator is like a promise to use the same size tile for both colors. Before drawing a big grid, ask a friend to suggest a smaller one. Would the same paper pieces still fit exactly along its lines?

## Look for an easier name

*Example 13.3.* Add $`\frac{3}{8}` and $`\frac{1}{4}` using eighths.

*Proof.* Cut each quarter in two. One quarter becomes two eighths. The first fraction is already in eighths, so leave it alone.

$$`\frac{3}{8}+\frac{1}{4} =\frac{3}{8}+\frac{2}{8}=\frac{5}{8}`

We could have made $`8\times4=32` pieces in a whole. Eighths let us work with fewer pieces.

*Lean.* easyEighths.
-/

theorem easyEighths :
    Same (part 1 4) (part 2 8) ∧
    Adds (part 3 8) (part 1 4) (part 5 8) ∧
    Adds (part 3 8) (part 1 4) (part 20 32) ∧
    8 < 8*4 := by
  decide +kernel

/-!
*Example 13.4.* Add $`\frac{3}{4}` and $`\frac{2}{3}`. How far past one whole do you go?

*Proof.* Use twelfths. Each quarter holds three twelfths, so three quarters give nine. Each third holds four twelfths, so two thirds give eight. Add to get seventeen twelfths. Set aside twelve for a whole. Five twelfths go past the end.

$$`\frac{3}{4}+\frac{2}{3}=\frac{17}{12}=1\frac{5}{12}`

*Lean.* pastOne.
-/

theorem pastOne :
    Same (part 3 4) (part 9 12) ∧
    Same (part 2 3) (part 8 12) ∧
    Adds (part 3 4) (part 2 3) (part 17 12) ∧
    Same (part 17 12) (mixed 1 5 12) := by
  decide +kernel

/-!
*Figure 13. A row and a column.*

Follow the dots from the first two sheets to the last. How many sixths have dark dots? How many have white dots?

## Exercises

*Exercise 13.1.* A border uses $`\frac{1}{2}` yard of green tape and $`\frac{3}{10}` yard of white tape. How long is the border?

*Hint.* Picture half of ten equal spaces.

*Solution 13.1.* Half a yard is five tenths. Add three tenths to get eight tenths of a yard. Pair up the tenths to give the shorter name, four fifths of a yard.

*Lean.* tapeBorder.
-/

theorem tapeBorder :
    Same (part 1 2) (part 5 10) ∧
    Adds (part 1 2) (part 3 10) (part 8 10) ∧
    Same (part 8 10) (part 4 5) := by
  decide +kernel

/-!
*Exercise 13.2.* A friend says $`\frac{1}{2}+\frac{1}{4}=\frac{2}{6}`. Can you spot the trouble just by comparing sizes? Then fix the sum.

*Hint.* Would adding a quarter leave you with less than a half?

*Solution 13.2.* Two sixths is smaller than three sixths, which is a half. Adding a quarter must take us past a half. Two quarters plus one quarter gives three quarters.

*Lean.* compareBeforeAdding.
-/

theorem compareBeforeAdding :
    2 < 3 ∧ Same (part 3 6) (part 1 2) ∧
    Same (part 1 2) (part 2 4) ∧
    Adds (part 1 2) (part 1 4) (part 3 4) ∧
    3 > 2 ∧ ¬ Same (part 2 6) (part 3 4) := by
  decide +kernel

/-!
*Exercise 13.3.* Add $`\frac{1}{6}+\frac{1}{4}` in two ways. Try twelfths and then twenty-fourths.

*Hint.* How many smaller parts fit in each sixth? In each quarter?

*Solution 13.3.* In twelfths, add two and three to get five twelfths. In twenty-fourths, add four and six to get ten twenty-fourths. Matching the smaller pieces in pairs shows the answers agree.

*Lean.* twoGrids.
-/

theorem twoGrids :
    Same (part 1 6) (part 2 12) ∧
    Same (part 1 4) (part 3 12) ∧
    Same (part 1 6) (part 4 24) ∧
    Same (part 1 4) (part 6 24) ∧
    Adds (part 1 6) (part 1 4) (part 5 12) ∧
    Adds (part 1 6) (part 1 4) (part 10 24) ∧
    Same (part 5 12) (part 10 24) := by
  decide +kernel

/-!
*Exercise 13.4.* Two kite tails should match. One uses $`\frac{1}{2}` yard and $`\frac{1}{6}` yard. The other uses $`\frac{1}{3}` yard and $`\frac{1}{4}` yard. You have a spare piece of $`\frac{1}{12}` yard. Where should it go?

*Hint.* Measure both tails in twelfths.

*Solution 13.4.* The first tail has six twelfths plus two twelfths, making eight twelfths. The other has four plus three, making seven twelfths. Sew the spare piece to the second tail. Both now measure eight twelfths of a yard.

*Lean.* matchingTails.
-/

theorem matchingTails :
    Adds (part 1 2) (part 1 6) (part 8 12) ∧
    Adds (part 1 3) (part 1 4) (part 7 12) ∧
    Adds (part 7 12) (part 1 12) (part 8 12) := by
  decide +kernel

/-!
# 14. A cut between marks

You are at the ribbon table. The marks on one ruler show sixths of a yard. The marks on another show quarters of a yard. A helper hands you a ribbon measured with the first ruler. A customer asks for a cut measured with the second.

Put the two rulers side by side. Line up the zeros. Try pointing to a quarter on the ruler marked in sixths. Where would you put an extra mark to help you?

## Same ruler, same pieces

*Example 14.1.* There is $`\frac{5}{6}` yard of ribbon. Cut off $`\frac{1}{4}` yard. The length left is $`\frac{7}{12}` yard.

*Proof.* Make a new ruler with twelve equal spaces in one yard. Each sixth is two of these spaces. The ribbon reaches the tenth mark after zero. Each quarter is three spaces.

Cover the first three spaces of the ribbon with your thumb. How many spaces of ribbon are still showing? Ten spaces take away three leaves seven.

$$`\frac{5}{6}-\frac{1}{4} =\frac{10}{12}-\frac{3}{12} =\frac{7}{12}`

Check by putting back the three spaces. They take you from seven twelfths back to ten twelfths.

*Lean.* ribbonCut.
-/

theorem ribbonCut :
    Same (part 5 6) (part 10 12) ∧
    Same (part 1 4) (part 3 12) ∧
    Leaves (part 5 6) (part 1 4) (part 7 12) ∧
    Adds (part 3 12) (part 7 12) (part 10 12) := by
  decide +kernel

/-!
*Theorem 14.2.* To take a smaller fraction from a larger fraction, first name both in pieces of the same size. Subtract the new counts. Keep the name of the pieces. This works for equal fractions too.

*Proof.* Make a grid with as many rows as the first denominator and as many columns as the second. Count the little pieces in the rows you have. Count the little pieces in the columns you need to take away.

You now have two counts of the same kind of piece. Remove the second count from the first. The pieces you took and the pieces left together give exactly the first count. That is the check for subtraction. With equal counts every piece goes away.

*Lean.* takeOnGrid, equalLengths.
-/

theorem takeOnGrid (a b m n : Nat)
    (h : 0 < m) (k : 0 < n) (fits : b*m ≤ a*n) :
    Leaves (part a m h) (part b n k)
      (part (a*n-b*m) (m*n) (Nat.mul_pos h k)) := by
  change (b*(m*n)+(a*n-b*m)*n)*m = a*(n*(m*n))
  rw [← Nat.mul_assoc b, ← Nat.add_mul,
      Nat.add_sub_of_le fits]
  simp only [Nat.mul_comm, Nat.mul_left_comm]

theorem equalLengths (a b m n : Nat)
    (h : 0 < m) (k : 0 < n) (e : a*n = b*m) :
    Leaves (part a m h) (part b n k) (part 0 1) := by
  change (b*1+0*n)*m = a*(n*1)
  simpa using e.symm

/-!
Try drawing the same cut on two lines of equal length. Label one in sixths and the other in twelfths. Which marks meet? Slide a finger along both lines until it reaches the end of the ribbon.

## Measure a gap

*Example 14.3.* One kite has a tail $`\frac{3}{4}` yard long. A second tail measures $`\frac{2}{3}` yard. The first one is longer by $`\frac{1}{12}` yard.

*Proof.* Lay the tails alongside each other, starting at zero. The first reaches nine twelfths of a yard. The second reaches eight twelfths. Only one space sticks out. To check, add a twelfth to the shorter length. Eight plus one brings us to nine twelfths, or three quarters.

*Lean.* tailGap.
-/

theorem tailGap :
    Same (part 3 4) (part 9 12) ∧
    Same (part 2 3) (part 8 12) ∧
    9-8 = 1 ∧
    Leaves (part 3 4) (part 2 3) (part 1 12) := by
  decide +kernel

/-!
*Example 14.4.* A yardstick has marks at $`\frac{1}{2}` yard and $`\frac{4}{8}` yard. The gap between those marks is zero.

*Proof.* Count four eighths from the start. That is halfway along the yardstick. Both marks are in the same place. Four eighths minus four eighths leaves no eighths.

*Lean.* sameMark.
-/

theorem sameMark :
    Same (part 1 2) (part 4 8) ∧
    Leaves (part 4 8) (part 1 2) (part 0 1) := by
  decide +kernel

/-!
*Figure 14. Cut at the third mark.*

Start at zero. Which mark shows the end of the ribbon? Count the spaces from the scissors to that mark.

## Exercises

*Exercise 14.1.* A spool holds $`\frac{7}{8}` yard of cord. Use $`\frac{1}{2}` yard. How much cord stays on the spool?

*Hint.* Think of the halfway mark in eighths.

*Solution 14.1.* Half a yard is four eighths. Subtract four eighths from seven eighths. Three eighths of a yard stay on the spool.

*Lean.* spoolLeft.
-/

theorem spoolLeft :
    Same (part 1 2) (part 4 8) ∧
    Leaves (part 7 8) (part 1 2) (part 3 8) := by
  decide +kernel

/-!
*Exercise 14.2.* Bo says $`\frac{4}{5}-\frac{1}{3}=\frac{3}{2}`. Spot a problem before you find the right answer.

*Hint.* Can cutting a piece off a ribbon shorter than a yard leave more than a yard?

*Solution 14.2.* Four fifths is below one. Three halves is above one. Bo's answer is already too big. Count in fifteenths. Twelve fifteenths minus five fifteenths leaves seven fifteenths.

*Lean.* bosCut.
-/

theorem bosCut :
    4 < 5 ∧ 3 > 2 ∧
    Same (part 4 5) (part 12 15) ∧
    Same (part 1 3) (part 5 15) ∧
    Leaves (part 4 5) (part 1 3) (part 7 15) ∧
    ¬ Leaves (part 4 5) (part 1 3) (part 3 2) := by
  decide +kernel

/-!
*Exercise 14.3.* How much must you add to $`\frac{3}{10}` of a yard to reach $`\frac{1}{2}` yard? Give the answer in fifths.

*Hint.* Turn the missing piece into a gap on the ruler.

*Solution 14.3.* Half a yard is five tenths. From three tenths to five tenths is a jump of two tenths. Two tenths make one fifth. Add that fifth back to check.

*Lean.* missingFifth.
-/

theorem missingFifth :
    Same (part 1 2) (part 5 10) ∧
    Same (part 2 10) (part 1 5) ∧
    Adds (part 3 10) (part 1 5) (part 1 2) := by
  decide +kernel

/-!
*Exercise 14.4.* A ribbon starts somewhere on a yardstick and ends at $`\frac{11}{12}` yard. Its length is $`\frac{2}{3}` yard. A pin sits at the halfway mark of the yardstick. How far is the pin from each end of the ribbon?

*Hint.* Find the hidden starting mark first. Make sure the pin is really on the ribbon.

*Solution 14.4.* The ribbon covers eight twelfths. Count back eight from eleven to get three. The ribbon starts at three twelfths. The pin is at six twelfths, between three and eleven. It is three twelfths, or one quarter of a yard, from the start. It is five twelfths of a yard from the other end.

*Lean.* hiddenStart.
-/

theorem hiddenStart :
    Same (part 2 3) (part 8 12) ∧
    Leaves (part 11 12) (part 2 3) (part 3 12) ∧
    Same (part 1 2) (part 6 12) ∧
    3 < 6 ∧ 6 < 11 ∧
    Leaves (part 1 2) (part 3 12) (part 1 4) ∧
    Leaves (part 11 12) (part 1 2) (part 5 12) := by
  decide +kernel

/-!
# 15. Trade a whole strip

At the workbench there is a stack of paper strips, each one a yard long. Beside the stack are shorter pieces. Pick up two whole strips and a half strip. How would you say the length you are holding? How would you write it?

A mixed number tells us about whole strips and part of another strip. Write $`2\frac{1}{2}` for two and a half. Keep a clear space on your desk for trading whole strips and pieces.

## Put the lengths together

*Example 15.1.* Join $`2\frac{1}{4}` yards to $`1\frac{2}{4}` yards. The total is $`3\frac{3}{4}` yards.

*Proof.* Put the two whole strips beside the one whole strip. There are three whole strips. Now count the loose quarters. One quarter and two quarters give three quarters. Lay those pieces after the three whole strips. Read the length as three and three quarters.

*Lean.* joinMixed, joinYards.
-/

theorem joinMixed (x a y b d : Nat) (h : 0 < d) :
    Adds (mixed x a d h) (mixed y b d h)
      (mixed (x+y) (a+b) d h) := by
  apply (likeParts _ _ _ _ h).mpr
  rw [Nat.add_mul]
  omega

theorem joinYards :
    2+1 = 3 ∧ 1+2 = 3 ∧
    Adds (mixed 2 1 4) (mixed 1 2 4)
      (mixed 3 3 4) := by
  decide +kernel

/-!
*Example 15.2.* Add $`1\frac{3}{4}` yards and $`2\frac{2}{3}` yards. The loose pieces make another whole yard with some left over.

*Proof.* Start with the whole strips. One and two make three. For the pieces use twelfths. Three quarters give nine twelfths. Two thirds give eight twelfths. You now have seventeen twelfths in loose pieces.

Trade twelve of those pieces for a whole strip. Five twelfths remain loose. Put the new strip with the other three.

$$`1\frac{3}{4}+2\frac{2}{3}=4\frac{5}{12}`

*Lean.* extraYard.
-/

theorem extraYard :
    Same (part 3 4) (part 9 12) ∧
    Same (part 2 3) (part 8 12) ∧
    9+8 = 17 ∧ 17-12 = 5 ∧
    Same (mixed 3 17 12) (mixed 4 5 12) ∧
    Adds (mixed 1 3 4) (mixed 2 2 3)
      (mixed 4 5 12) := by
  decide +kernel

/-!
## Take a strip apart

*Example 15.3.* You have $`3\frac{1}{5}` yards. A friend needs $`1\frac{4}{5}` yards. How much will you keep?

*Proof.* On the desk are three whole strips and just one loose fifth. You want to give away four loose fifths.

Take one of your whole strips and cut it into five equal pieces. Put those five with the fifth you already had. You have two whole strips and six loose fifths.

Give your friend one whole strip and four of the loose fifths. You keep one whole strip and two fifths.

$$`3\frac{1}{5}-1\frac{4}{5}=1\frac{2}{5}`

*Lean.* friendsShare.
-/

theorem friendsShare :
    Same (mixed 3 1 5) (mixed 2 6 5) ∧
    2-1 = 1 ∧ 6-4 = 2 ∧
    Leaves (mixed 3 1 5) (mixed 1 4 5)
      (mixed 1 2 5) := by
  decide +kernel

/-!
*Theorem 15.4.* You may trade one whole for a full set of equal pieces. If the fractions have the same denominator and you need more loose pieces for a subtraction, one such trade is enough. You must have enough length for the gift.

*Proof.* The denominator says how many pieces make one whole. Cut one strip into that many pieces. Your whole count goes down by one and the loose count goes up by the denominator. The paper is all still there.

The fraction in the gift is less than one whole. Even the fresh pieces alone are enough for that part. Take away the whole strips and the pieces the gift needs. You can check by adding back each group. You get the strips and pieces you had just after the trade.

*Lean.* tradeStrip, afterTrade.
-/

theorem tradeStrip (x a d : Nat) (h : 0 < d) :
    Same (mixed (x+1) a d h) (mixed x (d+a) d h) := by
  change ((x+1)*d+a)*d = (x*d+(d+a))*d
  rw [Nat.succ_mul, Nat.add_assoc]

theorem afterTrade (x a y b d : Nat) (h : 0 < d)
    (whole : y ≤ x) (small : b < d) :
    Leaves (mixed (x+1) a d h) (mixed y b d h)
      (mixed (x-y) (d+a-b) d h) := by
  apply (likeParts _ _ _ _ h).mpr
  have t := Nat.mul_le_mul_right d whole
  rw [Nat.sub_mul, Nat.succ_mul]
  omega

/-!
## Workshop · The seam you counted twice

A paper streamer will hang above the door. Put two paper strips on the table, end to end. Now slide one over the other a little way. Place a finger on the part with two layers. Where does the first strip end? Where does the second begin?

For this job the length of a streamer means the distance from one outside tip to the other. We call the part where two layers meet the overlap. Mark the overlap in gold on a drawing.

*Example 15.5.* Join a strip $`1\frac{1}{2}` yards long to one $`2\frac{1}{4}` yards long. Overlap them by $`\frac{1}{3}` yard. How long is the streamer?

*Proof.* Make a ruler in twelfths. The strips reach eighteen and 27 twelfths. If the tips just met, you would get 45 twelfths. The gold overlap takes four twelfths.

The count of 45 included that part twice. Keep one copy and take away the other. That leaves 41 twelfths. Pack 36 of them into three whole yards. The streamer measures $`3\frac{5}{12}` yards.

*Lean.* doorStrips, doorLength.

*Example 15.6.* Add a third strip $`1\frac{1}{4}` yards long. This time overlap the new join by a quarter yard. A child takes away the earlier overlap again. Should you?

*Proof.* The first streamer is already measured from tip to tip. Its 41 twelfths already count the old gold part just once.

The new strip has fifteen twelfths. Three of those lie on the old streamer. Twelve extend beyond it. The new length is 53 twelfths, or $`4\frac{5}{12}` yards. Check from the beginning. The three loose strips have sixty twelfths altogether. The two overlaps use seven of those twice. Count those seven just once to get 53.

*Lean.* longerDoor.

*Example 15.7.* Another team uses three strips of one and a half yards each. The two overlaps are equal and do not touch. The finished length is four yards. Recover the size of each overlap.

*Proof.* Three strips of one and a half yards give four and a half yards before any sliding. The missing length is half a yard. Both joins use the same amount, so fold that half in two. Each overlap is a quarter yard.

A smaller pair of equal overlaps would lose less than half a yard. A bigger pair would lose more. You can check the cut by counting quarters. Eighteen quarters with two quarters taken away give the sixteen quarters needed at the door.

*Lean.* seamCheck, equalSeams.
-/

theorem doorStrips :
    Same (mixed 1 1 2) (part 18 12) ∧
    Same (mixed 2 1 4) (part 27 12) ∧
    Adds (mixed 1 1 2) (mixed 2 1 4) (part 45 12) := by
  decide +kernel

theorem doorLength :
    Same (part 1 3) (part 4 12) ∧
    Leaves (part 45 12) (part 1 3) (part 41 12) ∧
    Same (part 41 12) (mixed 3 5 12) := by
  decide +kernel

theorem longerDoor :
    Same (mixed 1 1 4) (part 15 12) ∧
    Leaves (part 15 12) (part 1 4) (part 12 12) ∧
    Adds (part 41 12) (part 12 12) (mixed 4 5 12) ∧
    18+27+15 = 60 ∧ 60-(4+3) = 53 := by
  decide +kernel

theorem seamCheck :
    3*6 = 18 ∧ 18-2 = 16 ∧ 16 = 4*4 ∧
    Adds (part 1 4) (part 1 4) (part 1 2) ∧
    Leaves (mixed 4 1 2) (part 1 2) (part 4 1) := by
  decide +kernel

theorem equalSeams (p q : Nat) (h : 0 < q) :
    Adds (part p q h) (part p q h) (part 1 2) ↔
    Same (part p q h) (part 1 4) := by
  change (p*q+p*q)*2 = 1*(q*q) ↔ p*4 = 1*q
  rw [Nat.one_mul, Nat.one_mul, ← Nat.add_mul]
  rw [Nat.mul_right_comm (p+p) q 2]
  have e : (p+p)*2 = p*4 := by omega
  rw [e]
  constructor
  · intro t
    exact Nat.eq_of_mul_eq_mul_right h t
  · intro t
    rw [t]

/-!
*Figure 15. Open the gold strip.*

Look for the five pieces of gold. How many fifths do you have before you give any away? Which pieces escape the red lines?

## Exercises

*Exercise 15.1.* Join $`1\frac{1}{2}` yards and $`1\frac{3}{8}` yards of string. Do the loose parts make an extra whole?

*Hint.* Count the half in eighths.

*Solution 15.1.* The half gives four eighths. Add three eighths for seven eighths. That is one eighth short of a whole. Keep the two whole yards. The total is $`2\frac{7}{8}` yards.

*Lean.* looseEighths.
-/

theorem looseEighths :
    Same (part 1 2) (part 4 8) ∧ 4+3+1 = 8 ∧
    Adds (mixed 1 1 2) (mixed 1 3 8)
      (mixed 2 7 8) := by
  decide +kernel

/-!
*Exercise 15.2.* A roll holds $`5\frac{5}{6}` yards. Use $`2\frac{1}{3}` yards. Is a trade needed?

*Hint.* Compare the fractions in sixths first.

*Solution 15.2.* One third is two sixths. You have five sixths, enough to give two. The loose part left is three sixths, or a half. Five whole yards minus two leaves three. You keep $`3\frac{1}{2}` yards.

*Lean.* noTrade.
-/

theorem noTrade :
    Same (part 1 3) (part 2 6) ∧ 5-2 = 3 ∧
    Same (part 3 6) (part 1 2) ∧
    Leaves (mixed 5 5 6) (mixed 2 1 3)
      (mixed 3 1 2) := by
  decide +kernel

/-!
*Exercise 15.3.* Work out $`4\frac{1}{4}-2\frac{2}{3}`. Which pieces will you use for the trade?

*Hint.* Try twelfths for both mixed numbers.

*Solution 15.3.* One quarter gives three twelfths. Two thirds give eight twelfths. Open a whole to get twelve more twelfths. Now you have three wholes and fifteen twelfths. Take away two wholes and eight twelfths. You keep $`1\frac{7}{12}`.

*Lean.* twelveMore.
-/

theorem twelveMore :
    Same (mixed 4 1 4) (mixed 3 15 12) ∧
    Same (mixed 2 2 3) (mixed 2 8 12) ∧
    Leaves (mixed 4 1 4) (mixed 2 2 3)
      (mixed 1 7 12) := by
  decide +kernel

/-!
*Exercise 15.4.* Two pieces of ribbon total $`5\frac{1}{2}` yards. The longer piece is half a yard longer than the shorter one. Can you find both lengths?

*Hint.* Imagine snipping the extra half yard from the longer ribbon. Split the remaining length into two equal parts.

*Solution 15.4.* Set the half yard aside. Five yards remain. Give each ribbon two whole yards. Split the last yard in half. Each equal piece now measures $`2\frac{1}{2}` yards. Put the extra half back on one. That ribbon measures three yards. Check both clues. Three yards and two and a half yards make five and a half yards. The gap is half a yard.

*Lean.* twoLengths.
-/

theorem twoLengths :
    Leaves (mixed 5 1 2) (part 1 2) (part 5 1) ∧
    Adds (mixed 2 1 2) (mixed 2 1 2) (part 5 1) ∧
    Adds (mixed 2 1 2) (part 1 2) (part 3 1) ∧
    Adds (part 3 1) (mixed 2 1 2) (mixed 5 1 2) ∧
    Leaves (part 3 1) (mixed 2 1 2) (part 1 2) := by
  decide +kernel

end S5.Joins

/-!
# 16. Bows in a basket
-/

namespace S5.Workshop

/-!
At the kite workshop there is a basket of little bows. Asha will tie some to a long tail. She wants three fifths of the bows. Which bows should she take?

Draw a ring around the whole basket. Imagine it holds twenty bows, all loose. Each bow has to stay in one piece. Asha can move them around, so she makes piles on the table. Put twenty buttons on your own table to follow her.

## Make the piles first

*Example 16.1.* Find $`\frac{3}{5}` of twenty bows.

*Proof.* Lay out five empty paper cups. Put one bow in each cup and go around again. After four rounds every cup has four bows. Check by counting five fours to get twenty.

One fifth is one cupful. Asha tips out three cups. That gives her twelve bows. The other two cups hold eight. Check that twelve and eight put all twenty back in the basket.

*Lean.* fiveCups.

*Example 16.2.* Asha takes twelve bows. Suppose you missed the first count. How can you recover the size of the basket if you know those twelve were three fifths of it?

*Proof.* Lay the twelve in three equal rows. The four bows in one row stand for one fifth of the whole. Make five rows of four. There must have been twenty bows. If another basket gave the same twelve, its fifth would have to be the same size, four bows. That fixes the whole basket.

*Lean.* recoverBows.
-/

abbrev portion (a b whole picked : Nat) : Prop :=
  0 < b ∧ b * picked = a * whole

theorem fiveCups :
    5*4 = 20 ∧ 3*4 = 12 ∧ portion 3 5 20 12 ∧
    2*4 = 8 ∧ 12+8 = 20 := by decide

theorem recoverBows (n : Nat) :
    portion 3 5 n 12 ↔ n = 20 := by
  unfold portion
  omega

/-!
## What if the piles do not work?

*Example 16.3.* Sol has eighteen bows. He wants three fifths of them. Can he take exactly that many whole bows?

*Proof.* Try putting three in each of five cups. Three bows remain. This alone might leave you wondering if there is some other way to find the answer.

Try a check that works even without the cups. Five copies of a three-fifths share should give three baskets. That would be $`3\times18=54` bows. Five copies of ten give only fifty. Five copies of eleven give fifty-five. There is no whole number between ten and eleven, so there is no exact share in whole bows.

*Lean.* awkwardCount, noWholeShare.

*Theorem 16.4.* Suppose a basket divides into equal cupfuls with nothing left over. Use one cup for each part named by the bottom number of the fraction. Take as many cups as the top number asks for, up to the whole basket. The count passes the copies check.

*Proof.* Make a rectangle of cups. Put one row for each copy of the share. The number of rows is the bottom number. The number of cups across is the top number.

Count by rows and you have all the copies of the share. Count by columns and each column contains a whole basket. There are as many columns as the top number. Both counts include the very same bows. And the check fixes the answer. Two different shares could never give equal totals when you make the same positive number of copies of each.

*Lean.* shareFixed, cupsCheck.
-/

theorem awkwardCount :
    5*3+3 = 18 ∧ 3*18 = 54 ∧
    5*10 < 54 ∧ 54 < 5*11 := by decide

theorem noWholeShare (n : Nat) :
    ¬ portion 3 5 18 n := by
  unfold portion
  omega

theorem shareFixed (a b n x y : Nat)
    (hx : portion a b n x) (hy : portion a b n y) :
    x = y := by
  exact Nat.eq_of_mul_eq_mul_left hx.1
    (hx.2.trans hy.2.symm)

theorem cupsCheck (a b k : Nat) (hb : 0 < b)
    (fit : a ≤ b) :
    portion a b (b*k) (a*k) ∧ a*k ≤ b*k := by
  refine ⟨⟨hb, ?_⟩, Nat.mul_le_mul_right k fit⟩
  rw [Nat.mul_left_comm]

/-!
*Figure 16. One basket on the table.*

Point to the cupful that stands for one fifth. Cover the blue cups. How many bows can you still see?

## Exercises

*Exercise 16.1.* A bag holds 28 clips. Three quarters are green. How many are green? How many are left?

*Hint.* Draw four pockets and put the same number of dots in each.

*Solution 16.1.* Four sevens give 28. Three pockets have 21 clips. That leaves seven. The two counts add back to 28.

*Lean.* clips.

*Exercise 16.2.* Two thirds of a stack of cards is fourteen cards. How many cards are in the stack?

*Hint.* Which two piles are already on the table?

*Solution 16.2.* Fourteen splits into two sevens. Each seven is one third. The stack has three sevens, or 21 cards. There is no other size for one of the three equal piles.

*Lean.* stack.

*Exercise 16.3.* Of 36 bells, two thirds are round. A quarter of the round bells are red. How many red round bells are there?

*Hint.* Name the group to use for the second step.

*Solution 16.3.* Two groups of twelve make 24 round bells. Look only at those 24. A quarter of them is six. Taking a quarter of the starting 36 would give nine and would answer a different question.

*Lean.* roundBells.

*Exercise 16.4.* A bag holds more than twenty but fewer than forty bows. Both one fourth and one sixth of the bag give whole counts. A helper says a sixth is more than four bows. What is in the bag?

*Hint.* Try six equal rows. Which row lengths keep the total inside the two limits?

*Solution 16.4.* Six rows of five give thirty. Six rows of six give 36. Shorter rows fail the helper’s test and longer rows give at least 42. Thirty cannot split into four equal piles of whole bows. But 36 gives four nines and six sixes. The bag holds 36 bows.

*Lean.* candidates, bagSize.
-/

theorem clips :
    4*7 = 28 ∧ portion 3 4 28 21 ∧
    21+7 = 28 := by decide

theorem stack (n : Nat) :
    portion 2 3 n 14 ↔ n = 21 := by
  unfold portion
  omega

theorem roundBells :
    portion 2 3 36 24 ∧ portion 1 4 24 6 ∧
    portion 1 4 36 9 ∧ 6 ≠ 9 := by decide

theorem candidates (n s : Nat) (h : 20 < n ∧ n < 40)
    (hs : portion 1 6 n s) (big : 4 < s) :
    (s = 5 ∧ n = 30) ∨ (s = 6 ∧ n = 36) := by
  unfold portion at hs
  omega

theorem bagSize (n : Nat) :
    (20 < n ∧ n < 40 ∧
      (∃ q, portion 1 4 n q) ∧
      (∃ s, portion 1 6 n s ∧ 4 < s)) ↔ n = 36 := by
  constructor
  · rintro ⟨_, _, ⟨q, _, hq⟩, ⟨s, ⟨_, hs⟩, hb⟩⟩
    omega
  · rintro rfl
    exact ⟨by decide, by decide,
      ⟨9, by decide⟩, ⟨6, by decide⟩⟩

/-!
# 17. A part of a part

Make a paper window for the kite shed. Fold a rectangle into five equal columns. Open it and color the first three columns blue. Now fold the whole sheet the other way into four equal rows. Mark the first two rows with light pencil stripes.

Hold the sheet near a window. Look for three different things. Where is there blue ink? Where are there pencil stripes? Where do both marks fall on the same paper?

## A window with two marks

*Example 17.1.* How much of the whole window has both marks? Say it in twentieths and in tenths.

*Proof.* Count five columns of four little panes. All twenty are the same size. The blue part has three columns, so twelve panes are blue. The stripes reach across two of the four rows.

In each blue column two panes have stripes. That gives six panes with both marks. It is $`\frac{6}{20}` of the whole window. Pair the panes vertically in each column. Three of ten pairs have both marks. We can also say $`\frac{3}{10}`.

*Lean.* window.

*Example 17.2.* Read the same picture in two ways. What is $`\frac{2}{4}` of $`\frac{3}{5}`? What is $`\frac{3}{5}` of $`\frac{2}{4}`?

*Proof.* Start with twelve blue panes. Keep two rows out of four to get six. Start again with the ten striped panes. Keep three columns out of five to get six. You land on exactly the same little rectangle. Each answer is six twentieths of the whole.

*Lean.* bothWays.
-/

abbrev product (a b c d p q : Nat) : Prop :=
  0 < b ∧ 0 < d ∧ 0 < q ∧
    (a*c)*q = p*(b*d)

theorem window :
    5*4 = 20 ∧ 3*4 = 12 ∧ 3*2 = 6 ∧
    6*10 = 3*20 ∧ product 2 4 3 5 3 10 := by
  decide

theorem bothWays :
    portion 2 4 12 6 ∧ portion 3 5 10 6 ∧
    product 2 4 3 5 6 20 ∧
    product 3 5 2 4 6 20 := by decide

/-!
## From a drawing to a rule

The word “of” in these questions asks us to multiply. The times sign lets us put the whole picture in one line.

*Theorem 17.3.* To take a fraction of a fraction on a grid, multiply the top numbers to count the panes with both marks. Multiply the bottom numbers to count all the panes. Each bottom number must be positive and each fraction must fit in one whole for this drawing.

*Proof.* Use the first bottom number for the rows and the second for the columns. Every row has one pane for each column. This makes the product of the bottom numbers.

Choose the rows called for by the first top number. In every chosen row, mark the number of columns called for by the second top number. Count the marks row by row. This gives the product of the two top numbers. Every marked pane fits in the original rectangle.

*Lean.* countRows, markedRectangle.

*Example 17.4.* Asha wants $`\frac{2}{3}` of $`\frac{3}{4}` of a sheet. Is it more than half the sheet?

*Proof.* Draw three rows and four columns. Two rows of three panes give six marked panes. Six out of twelve is exactly half. Asha gets half the sheet. There is no extra paper beyond that half.

*Lean.* halfSheet.
-/

theorem countRows (rows cols : Nat) :
    (List.replicate rows cols).sum = rows*cols := by
  induction rows with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ, List.sum_cons, ih,
        Nat.succ_mul, Nat.add_comm]

theorem markedRectangle (a b c d : Nat)
    (hb : 0 < b) (hd : 0 < d)
    (rows : a ≤ b) (cols : c ≤ d) :
    product a b c d (a*c) (b*d) ∧ a*c ≤ b*d := by
  exact ⟨⟨hb, hd, Nat.mul_pos hb hd, rfl⟩,
    Nat.mul_le_mul rows cols⟩

theorem halfSheet :
    2*3 = 6 ∧ 3*4 = 12 ∧ 2*6 = 12 ∧
    product 2 3 3 4 1 2 := by decide

/-!
*Figure 17. Ink and pencil on a paper window.*

Count the panes with both marks. Now turn the page sideways. Can you see the same group in a different order?

## Exercises

*Exercise 17.1.* Three quarters of a sheet are yellow. You punch tiny holes in one third of the yellow part. What fraction of the sheet is in the area you punch?

*Hint.* Try three rows and four columns.

*Solution 17.1.* One row in three yellow columns gives three panes out of twelve. That makes one quarter of the original sheet.

*Lean.* yellow.

*Exercise 17.2.* Find three fifths of two thirds. Would you get the same amount by taking two thirds of three fifths?

*Hint.* Turn the drawing a quarter turn.

*Solution 17.2.* Three rows of two give six of fifteen. Two rows of three give six of fifteen too. Bundle the panes in threes. Each answer is two fifths.

*Lean.* turnGrid.

*Exercise 17.3.* A patch covers four fifths of a sheet. Half the patch has stars. The rest of the patch has moons. What part of the sheet has no stars, counting the bare paper too?

*Hint.* Mark the stars first. Keep every pane without a star.

*Solution 17.3.* Use two rows of five. Four of ten panes have stars. Six have no stars. Those six include four with moons and two bare ones. They take up three fifths of the sheet.

*Lean.* noStars.

*Exercise 17.4.* A print has six rows and seven columns. It has exactly twelve panes with both marks. One mark fills some whole rows. The other fills some whole columns. Find every possible pair of counts.

*Hint.* Try each row count from one to six. Can you fill the same number of panes in each chosen row?

*Solution 17.4.* One row would need twelve columns. Two rows need six, three need four and four need three. Five equal rows cannot make twelve. Six rows need two columns. The four pairs that fit are $`(2,6)`, $`(3,4)`, $`(4,3)` and $`(6,2)`.

*Lean.* allPrints.
-/

theorem yellow :
    1*3 = 3 ∧ 3*4 = 12 ∧
    product 1 3 3 4 1 4 := by decide

theorem turnGrid :
    3*2 = 6 ∧ 2*3 = 6 ∧ 6*5 = 2*15 ∧
    product 3 5 2 3 2 5 ∧
    product 2 3 3 5 2 5 := by decide

theorem noStars :
    product 1 2 4 5 4 10 ∧ 10-4 = 6 ∧
    4+2 = 6 ∧ 6*5 = 3*10 := by decide

theorem allPrints (r c : Nat) :
    (r ≤ 6 ∧ c ≤ 7 ∧ r*c = 12) ↔
    (r = 2 ∧ c = 6) ∨ (r = 3 ∧ c = 4) ∨
    (r = 4 ∧ c = 3) ∨ (r = 6 ∧ c = 2) := by
  constructor
  · rintro ⟨hr, hc, h⟩
    have cases : r = 0 ∨ r = 1 ∨ r = 2 ∨
        r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 := by omega
    rcases cases with h0|h0|h0|h0|h0|h0|h0 <;>
      subst r <;> omega
  · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    all_goals decide

/-!
# 18. How many lengths fit?

The tail maker has a measuring strip. She lays it down, makes a mark, lifts the strip and starts again at the mark. Each time she counts one more length. Sometimes she gets to the end of the ribbon in the middle of a length.

Cut two paper strips of equal length. Let each stand for one yard of ribbon. Mark eighths on both. You can place them end to end when a question needs more than one yard.

## Change the measuring stick

*Example 18.1.* You have $`\frac{3}{4}` yard. Each short loop uses $`\frac{1}{8}` yard. How many loops can you make with no ribbon lost?

*Proof.* A quarter yard covers two eighths. Three quarters cover six eighths. Move a paper marker across that much ribbon, one eighth at a time. You can make six loops. Check that six copies of the length for one loop use exactly three quarters of a yard.

*Lean.* smallLoops.

*Example 18.2.* The new loops need $`\frac{3}{8}` yard each. Keep the same piece of ribbon. Will there be enough for three loops?

*Proof.* Mark the piece in eighths again. One jump of three eighths reaches halfway along the piece. A second jump finishes it. Three jumps would use nine eighths and the piece has only six. There is enough for two loops.

*Lean.* largeLoops.
-/

abbrev measures (a b c d x y : Nat) : Prop :=
  0 < c ∧ product x y c d a b

theorem smallLoops :
    1*8 = 2*4 ∧ 3*8 = 6*4 ∧
    measures 3 4 1 8 6 1 := by decide

theorem largeLoops :
    2*3 = 6 ∧ 6 < 3*3 ∧
    measures 3 4 3 8 2 1 := by decide

/-!
## A piece of one loop

*Example 18.3.* Now use five eighths of a yard. One loop still needs three eighths. How many loop lengths are there? How many complete loops can you make?

*Proof.* Take three of the five little pieces for the first loop. Two eighths of a yard remain. To name that remainder in loop lengths, point at one full loop on your drawing. It has three little pieces. Two little pieces make two thirds of a loop length.

The answer to the measuring question is $`1\frac{2}{3}` loop lengths. The answer to the making question is one complete loop. The extra two thirds of a loop length cannot close a second loop.

*Lean.* shortEnd, completeLoops.

*Theorem 18.4.* To divide by a positive fraction, turn the second fraction upside down and multiply. The answer counts lengths, including any part of a length.

*Proof.* Call the available ribbon $`\frac{a}{b}` yard and the size of one length $`\frac{c}{d}` yard. The letters stand for whole numbers. Both bottom numbers and the size of a length must be greater than zero.

Split each of the $`b` parts of a yard into $`d` equal pieces. This makes $`b\times d` tiny pieces in a yard. The available ribbon holds $`a\times d` tiny pieces. One measuring length holds $`c\times b` tiny pieces.

Take the pieces you have as the top number. Use the pieces in one measuring length as the bottom number. Your count of lengths is

$$`\frac{a\times d}{b\times c}=\frac{a}{b}\times\frac{d}{c}.`

To check, multiply that count by the size of a length. Group the factors back into the two counts of tiny pieces. You get the available ribbon again.

There is also a way to check any answer a friend suggests. Write the suggested number of lengths as a fraction. The top number counts copies of the measuring stick. The bottom number counts copies of the available ribbon. Put those two lines of copies side by side. They must reach the same end. In tiny pieces that is just the test for equivalent fractions.

*Lean.* tinyPieces, turnMeasure, testMeasure.
-/

theorem shortEnd :
    5-3 = 2 ∧ 3+2 = 5 ∧
    measures 2 8 3 8 2 3 ∧
    measures 5 8 3 8 5 3 := by decide

theorem completeLoops (n : Nat) :
    3*n ≤ 5 ↔ n ≤ 1 := by omega

theorem tinyPieces (a b c d : Nat)
    (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    0 < b*d ∧ product a b d c (a*d) (b*c) ∧
    a*(b*d) = (a*d)*b ∧
    c*(b*d) = (b*c)*d := by
  refine ⟨Nat.mul_pos hb hd,
    ⟨hb, hc, Nat.mul_pos hb hc, rfl⟩, ?_⟩
  constructor <;> ac_rfl

theorem turnMeasure (a b c d : Nat)
    (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    measures a b c d (a*d) (b*c) := by
  refine ⟨hc, Nat.mul_pos hb hc, hd, hb, ?_⟩
  ac_rfl

theorem testMeasure (a b c d x y : Nat)
    (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hy : 0 < y) :
    measures a b c d x y ↔
    x * (b*c) = y * (a*d) := by
  have u : (x*c)*b = x*(b*c) := by ac_rfl
  have v : a*(y*d) = y*(a*d) := by ac_rfl
  constructor
  · intro h
    exact u.symm.trans (h.2.2.2.2.trans v)
  · intro h
    exact ⟨hc, hy, hd, hb,
      u.trans (h.trans v.symm)⟩

/-!
*Figure 18. Two ways to name the gold piece.*

Follow the first bracket with a finger. That tells you how long one loop must be. Which part of the next bracket has ribbon?

## Exercises

*Exercise 18.1.* How many quarter-yard lengths are in two yards?

*Hint.* Use two paper strips.

*Solution 18.1.* Each yard contains four quarters. Two yards give eight. Eight quarter yards make two yards again.

*Lean.* quarterYards.

*Exercise 18.2.* A spool has $`\frac{7}{10}` yard. A tie takes $`\frac{1}{5}` yard. How many tie lengths does the spool hold?

*Hint.* Write both amounts in tenths of a yard.

*Solution 18.2.* A tie uses two tenths. Seven tenths give three pairs and one extra tenth. That last tenth is half of a tie. The spool holds three and a half tie lengths.

*Lean.* ties.

*Exercise 18.3.* A red length is two thirds of a yard. A blue length is three quarters of a yard. What part of a blue length is one red length?

*Hint.* Draw twelve equal pieces for a yard.

*Solution 18.3.* The red length covers eight pieces. The blue length covers nine. One red length is eight ninths of a blue length. It is a little too short for a whole blue length.

*Lean.* twoColors.

*Exercise 18.4.* A spool holds more than two but less than three yards. It gives an exact whole number of three-eighths lengths and also an exact whole number of quarter-yard lengths. Find every possible spool size.

*Hint.* Count eighths. The total must fit into both piles of three and piles of two.

*Solution 18.4.* There must be more than sixteen and fewer than 24 eighths. The multiples of three here are eighteen and 21. Only eighteen is even. The spool holds eighteen eighths, or two and a quarter yards. It gives six long lengths or nine short ones.

*Lean.* spoolCount, spoolSize, spoolCheck.
-/

theorem quarterYards :
    2*4 = 8 ∧ measures 2 1 1 4 8 1 := by decide

theorem ties :
    1*10 = 2*5 ∧ 3*2+1 = 7 ∧
    measures 1 10 1 5 1 2 ∧
    measures 7 10 1 5 7 2 := by decide

theorem twoColors :
    2*12 = 8*3 ∧ 3*12 = 9*4 ∧ 8 < 9 ∧
    measures 2 3 3 4 8 9 := by decide

theorem spoolCount (n k : Nat)
    (lo : 16 < n) (hi : n < 24) (h : n = 3*k) :
    n = 18 ∨ n = 21 := by omega

theorem spoolSize (n r s : Nat) :
    (16 < n ∧ n < 24 ∧ n = 3*r ∧ n = 2*s) ↔
    (n = 18 ∧ r = 6 ∧ s = 9) := by omega

theorem spoolCheck :
    18*4 = (2*4+1)*8 ∧
    measures 9 4 3 8 6 1 ∧
    measures 9 4 1 4 9 1 := by decide

/-!
# 19. The share on each table

Mara carries a roll of gold paper past four tables. She knows how much paper is left on the roll. The children at the tables will each need some of it. Think about the two questions she might hear.

“How many strips of this size can you cut?” A child shows Mara a sample strip.

“How much can each table have?” A child points to the tables.

Act out both questions with paper. In the first question, put down a strip of known size again and again. In the second, put down a blank card for each table. The strip size is the mystery this time.

## The unknown is a size

*Example 19.1.* Share three fifths of a roll equally among four tables. How much of a roll does each table get?

*Proof.* Cut each fifth into four equal lengths. One fifth now gives one piece to each table. Five fifths would give twenty such pieces, so one piece is one twentieth of a roll.

Mara has three fifths. Give each table one piece from each fifth. That makes three twentieths at a table. Four lots of three twentieths use twelve twentieths. That is the three fifths she started with.

*Lean.* tables.

*Example 19.2.* A different roll has six sevenths left. Divide that amount between two tables. Can Mara share it without making any new marks between the seventh marks?

*Proof.* Six seventh-sized pieces make two equal piles of three. Each table gets three sevenths of a roll. Cutting every seventh in half would also work. That would give six fourteenths per table. Pair those little pieces to get the very same three sevenths.

*Lean.* noNewMarks.
-/

abbrev shared (a b n p q : Nat) : Prop :=
  0 < n ∧ product n 1 p q a b

theorem tables :
    5*4 = 20 ∧ 3*4 = 12 ∧
    12*5 = 3*20 ∧ shared 3 5 4 3 20 := by decide

theorem noNewMarks :
    2*3 = 6 ∧ shared 6 7 2 3 7 ∧
    shared 6 7 2 6 14 ∧ 6*7 = 3*14 := by decide

/-!
## Share now or cut first?

*Theorem 19.3.* To share any fraction of a roll equally among a positive whole number of tables, you may keep the top number and multiply the bottom number by the number of tables.

*Proof.* Mark each whole roll in the original equal parts. Take each part you have and cut it into one equal piece for every table. The number of little pieces in a whole roll is the old bottom number times the number of tables.

Every table gets one little piece from each part you had. This is why the old top number stays. Gather the little pieces by the parts they came from. Each part is back together. You have used exactly the starting amount.

*Lean.* tableRule.

*Example 19.4.* A helper shares $`1\frac{1}{2}` rolls among three tables. She decides to share the full roll first and the extra half later. Will her answer agree with the rule?

*Proof.* Share one whole roll in thirds. Each table has a third. Split half a roll into three pieces. Each piece is a sixth of a roll. A third plus a sixth makes three sixths, or a half.

Now use the rule. One and a half rolls is three halves. Keep the three and multiply the two by three. This gives three sixths at every table, just as before.

*Lean.* twoDeliveries.
-/

theorem tableRule (a b n : Nat)
    (hb : 0 < b) (hn : 0 < n) :
    shared a b n a (b*n) := by
  refine ⟨hn, Nat.zero_lt_one, Nat.mul_pos hb hn,
    hb, ?_⟩
  rw [Nat.one_mul]
  ac_rfl

theorem twoDeliveries :
    shared 1 1 3 1 3 ∧ shared 1 2 3 1 6 ∧
    1*6 = 2*3 ∧ 2+1 = 3 ∧ 3*2 = 6 ∧
    shared 3 2 3 3 6 ∧ shared 3 2 3 1 2 := by
  decide

/-!
*Figure 19. A letter for each table.*

Follow the three pieces with the letter B. Which of the original fifths gave a piece to table B? What is still on the roll?

## Exercises

*Exercise 19.1.* Five makers share two yards of cord equally. How many yards go to each?

*Hint.* Hand out pieces of the first yard and then of the second.

*Solution 19.1.* Each yard gives one fifth to each maker. That makes two fifths of a yard each. Five shares use ten fifths, the two full yards.

*Lean.* makers.

*Exercise 19.2.* A bag holds three quarters of a cup of blue beads. Share it among six trays. Give the answer in eighths of a cup.

*Hint.* How many eighths are in one quarter?

*Solution 19.2.* Each quarter has two eighths. The three quarters supply six eighths, enough for one eighth of a cup on each tray.

*Lean.* beads.

*Exercise 19.3.* Kit divides a half roll by three. Pip divides a half roll by a third of a roll. Which answer names a length? Which counts lengths?

*Hint.* Draw a half roll as three sixths.

*Solution 19.3.* Kit hands one sixth of a roll to each of three people. Pip fits a two-sixths strip into three sixths and has one sixth left. That is half of the measuring strip. Pip counts one and a half strip lengths.

*Lean.* kitAndPip.

*Exercise 19.4.* Mara divides a roll remnant equally among several tables. Each gets one eighth of a roll. If one more table joined in, each would get one tenth. Find the original number of tables and the amount of paper.

*Hint.* Use fortieths. How much would each old table give up? Who gets those pieces?

*Solution 19.4.* One eighth is five fortieths. One tenth is four fortieths. Each old table gives up one fortieth. The new table needs four, so there were exactly four old tables. Their four eighths made half a roll. The five new shares of one tenth use that same half.

*Lean.* lostPiece, oneMoreTable.
-/

theorem makers :
    shared 1 1 5 1 5 ∧ shared 2 1 5 2 5 ∧
    5*2 = 10 ∧ 10 = 2*5 := by decide

theorem beads :
    1*8 = 2*4 ∧ 3*2 = 6 ∧
    shared 3 4 6 1 8 := by decide

theorem kitAndPip :
    shared 1 2 3 1 6 ∧ measures 1 2 1 3 3 2 ∧
    1*6 = 3*2 ∧ 1*6 = 2*3 ∧ 3-2 = 1 ∧
    measures 1 6 1 3 1 2 := by decide

theorem lostPiece :
    5*8 = 40 ∧ 4*10 = 40 ∧ 5-4 = 1 ∧
    shared 1 2 4 1 8 ∧ shared 1 2 5 1 10 := by
  decide

theorem oneMoreTable (n q : Nat) :
    (q = n*5 ∧ q = (n+1)*4) ↔
    (n = 4 ∧ q = 20) := by omega

/-!
# 20. The missing cutting plan

Kites are ready for the festival. One roll of white ribbon lies on the cutting table. Beside it is a card.

“Make 24 tails. Long tails for sun kites, short tails for moon kites. Use the whole roll.”

The roll holds fourteen yards. A sun tail uses three quarters of a yard and a moon tail uses half a yard. These lengths include everything needed for tying. The makers can cut exactly at their marks.

A gust of wind has taken the list of how many kites of each kind are in the shed. Can the cutters start work before someone runs to count the kites?

## Pretend they are all short

*Example 20.1.* How far off would we be if we made 24 short tails?

*Proof.* Two short tails use one yard. Twelve pairs would use twelve yards. Fourteen yards would leave two yards, or eight quarters, on the roll. We need to use those eight quarters. Keep the scissors on the table for now.

*Lean.* firstTry.

*Example 20.2.* Change a drawing of one short tail to a long one. How many drawings should we change to use up the extra ribbon?

*Proof.* The short tail needs two quarters. The long one needs three. Add one quarter for each change. The eight spare quarters let us change exactly eight drawings.

Eight sun tails use 24 quarters, or six yards. The other sixteen tails use eight yards. Six plus eight gives fourteen. We can cut the roll exactly as the card asks.

*Lean.* changes.

*Theorem 20.3.* The card and the two tail lengths leave only one possible count of each kind of kite.

*Proof.* Imagine a second plan. Put two quarters of ribbon beside every kite in that plan. This always takes 48 quarters. The roll has 56 quarters. There are eight quarters left.

Each sun kite needs exactly one of those extra quarters. No moon kite needs any. Since all the ribbon must be used, the second plan must also have eight sun kites and sixteen moon kites.

*Lean.* uniqueCut.
-/

theorem firstTry :
    measures 12 1 1 2 24 1 ∧ 14-12 = 2 ∧
    measures 2 1 1 4 8 1 := by decide

theorem changes :
    3-2 = 1 ∧ 8*3 = 24 ∧ 24 = 6*4 ∧
    product 8 1 3 4 6 1 ∧
    product 16 1 1 2 8 1 ∧ 6+8 = 14 := by decide

theorem uniqueCut (sun moon : Nat) :
    (sun+moon = 24 ∧ 3*sun+2*moon = 14*4) ↔
    (sun = 8 ∧ moon = 16) := by omega

/-!
## Two wholes to keep apart

*Example 20.4.* What fraction of the kites are suns? What fraction of the ribbon goes to them? Which is greater?

*Proof.* Eight of 24 kites are suns. That makes one third of the kites. Six of fourteen yards go to suns. That makes three sevenths of the ribbon.

Compare them in twenty-firsts. One third gives seven and three sevenths gives nine. The share of ribbon is greater. Each sun kite uses a longer piece than a moon kite. One count is about kites and the other is about yards.

*Lean.* twoShares.
-/

theorem twoShares :
    portion 1 3 24 8 ∧ portion 3 7 14 6 ∧
    1*21 = 7*3 ∧ 3*21 = 9*7 ∧ 7 < 9 ∧
    3*2 > 1*4 := by decide

/-!
## Workshop · The ribbon arrives in pieces

The card still says fourteen yards, eight sun tails and sixteen moon tails. But what if the ribbon comes in separate packets? Each tail must come from a single piece. The cutters may not join scraps.

Build the packets on paper. Draw one square for a quarter yard. Write a small sun over a group of three squares or a moon over a group of two. A group may not cross a packet edge.

*Example 20.5.* Suppose there are fourteen packets of one yard each. Can the cutters use all the ribbon to follow the card?

*Proof.* Look at one packet. It has four squares. A sun uses three and leaves a single square. Neither kind of tail fits in that last square.

Two moons would fill a packet exactly, but then where would we put the suns? Even the first sun would force a leftover. The total length is right and the cutting plan still fails.

*Lean.* shortPacket, packetScrap.

*Example 20.6.* Try seven packets of two yards each. Find every way to empty one such packet with no scraps. Ignore the order of the cuts.

*Proof.* A packet now has eight squares. Four moons fit exactly. Try one sun. It leaves five squares. Moons alone use pairs, so you need a second sun. Two suns take six squares and leave exactly one moon. Three suns would use nine squares. That is too many.

There are just two choices. Draw four moons on one card. Draw two suns and one moon on a second card. These are the only packet cards you will need.

*Lean.* doublePacket.

*Theorem 20.7.* Seven two-yard packets can fill the order. The number of packets of each kind is fixed even if the cutters rearrange the tails.

*Proof.* Each packet containing suns gives two of them. Use four such packets to get all eight suns. They also give four moons. Three packets remain. Cut four moons from each of those. The extra twelve moons bring the count to sixteen.

For the reverse check, cover the moon counts. You can tell from the eight suns alone that four packets must carry suns. Of the seven packets, that leaves exactly three for moons alone. Try mixing up the cards on the table. The two counts stay fixed.

*Lean.* packetOrder, packetTotals.
-/

theorem shortPacket (s m : Nat) :
    3*s+2*m = 4 ↔ s = 0 ∧ m = 2 := by omega

theorem packetScrap (s m : Nat)
    (sun : 0 < s) (fit : 3*s+2*m ≤ 4) :
    s = 1 ∧ m = 0 ∧ 4-(3*s+2*m) = 1 := by omega

theorem doublePacket (s m : Nat) :
    3*s+2*m = 8 ↔
    (s = 0 ∧ m = 4) ∨ (s = 2 ∧ m = 1) := by
  omega

theorem packetOrder (both moons : Nat) :
    (both+moons = 7 ∧ 2*both = 8) ↔
    (both = 4 ∧ moons = 3) := by omega

theorem packetTotals :
    7*2 = 14 ∧ 4*2 = 8 ∧ 3*4 = 12 ∧
    4*1+3*4 = 16 ∧ 8*3+16*2 = 14*4 := by
  decide

/-!
*Figure 20. Twenty-four places on the cutting board.*

Read one group of boxes at a time. Which groups show the sun tails? The pale boxes are empty spaces on the board. Count only boxes that hold ribbon.

## Exercises

*Exercise 20.1.* The cutters mark the six yards for the sun kites first. They cut three sun tails. How much ribbon is left in the sun section?

*Hint.* Count the remaining sun tails.

*Solution 20.1.* Five sun tails remain. They take fifteen quarters of a yard. That is three yards and three quarters. Check by adding the nine quarters already cut to get all 24 quarters.

*Lean.* sunRemainder.

*Exercise 20.2.* Half the sun kites and a quarter of the moon kites get a bell. What fraction of all the kites get a bell?

*Hint.* Find each count of bells before adding.

*Solution 20.2.* Half of eight is four. One quarter of sixteen is also four. Together that makes eight kites with bells. Eight out of 24 is one third.

*Lean.* bellKites.

*Exercise 20.3.* Suppose a new card asks for 24 tails and the entire roll is only $`11\frac{3}{4}` yards long. Can it be done with the same two lengths?

*Hint.* What is the least ribbon that could work?

*Solution 20.3.* Even 24 short tails need twelve yards. The new roll holds only 47 quarters and we need at least 48. Each change to a long tail costs another quarter. No plan fits.

*Lean.* tooShort.

*Exercise 20.4.* Make up a new card for 24 tails. A third kind, the star, needs one whole yard. Use exactly fifteen yards. Make twice as many sun tails as star tails. How many tails of each kind must the cutters make?

*Hint.* Draw 24 short tails. Change a group of three drawings at a time, one to a star and two to suns.

*Solution 20.4.* All short tails use twelve yards. The extra three yards give twelve quarters. A star needs two extra quarters and each of its two sun partners needs one extra quarter. Every group uses four extras.

Twelve extras make exactly three groups. We get three stars and six suns. The other fifteen are moons. Count the quarters to check. Twelve for stars, eighteen for suns and thirty for moons give sixty quarters, or fifteen yards. The three groups are forced, so only this plan works.

*Lean.* groupCost, onlyPlan.
-/

theorem sunRemainder :
    8-3 = 5 ∧ 5*3 = 15 ∧ 15 = 3*4+3 ∧
    3*3+15 = 24 ∧ product 5 1 3 4 15 4 := by
  decide

theorem bellKites :
    portion 1 2 8 4 ∧ portion 1 4 16 4 ∧
    4+4 = 8 ∧ portion 1 3 24 8 := by decide

theorem tooShort (sun moon : Nat)
    (total : sun+moon = 24) :
    11*4+3 < 48 ∧ 48 ≤ 3*sun+2*moon := by omega

theorem groupCost :
    15*4-24*2 = 12 ∧ (4-2)+2*(3-2) = 4 ∧
    3*4 = 12 ∧ 6*3 = 18 ∧ 15*2 = 30 ∧
    12+18+30 = 60 := by decide

theorem onlyPlan (star sun moon : Nat) :
    (star+sun+moon = 24 ∧ sun = 2*star ∧
      4*star+3*sun+2*moon = 15*4) ↔
    (star = 3 ∧ sun = 6 ∧ moon = 15) := by omega

end S5.Workshop

/-!
# Reading the Lean notebook

Begin with the drawing a child has made. Write underneath it what one unit represents. Then read the statement of a theorem in the notebook and say what each of its numbers counts. The same numeral might stand for a number of strips in one statement and the length of a strip in the next.

The references after the arguments lead to the main checks. Some arguments have supporting results. The accompanying proof map groups them together. Each block of code belongs to the lesson under which it appears.

## A strip and its parts

Find firstFold in Lesson 1. The list with entries six and six represents the two lengths in squares. The definition shares asks for a positive piece size and a nonempty list. It checks the sum against the specified whole and tests each listed length against the common size.

Look at the last part of firstFold. The letters stand for any two whole-number lengths satisfying the stated conditions. This part of the check would still be needed if a child happened to guess the correct answer on the first try.

Compare the definition names in Lesson 2. The size of one piece connects two counts with two lengths. Point out the multiplication for the whole, then the multiplication for the part in use. No instruction here asks a computer to divide a small whole number by a larger one and discard the remainder.

## A fraction can have several names

In Lesson 6 the test called same takes two pairs of whole numbers. Both denominators must be positive. The last equality counts pieces on a common grid. You can see the grid argument in Lesson 10 under gridNames and gridOrder.

Read Lesson 11 next. The record Piece carries its own evidence that the denominator is positive. Same tests equality of the amounts, so you need not insist that the printed pairs of numbers look alike. Find join and trace its two contributions to the top count. Find the definition Leaves in Lesson 12. Its order of arguments matters. The piece removed and the piece remaining must add back to the original.

For a useful review, ask where the whole enters each of these checks. A comparison of lengths on two paper strips is meaningful only after a common unit has been fixed. Matching a unit to a physical strip belongs to the reader’s interpretation of the model.

## Reversing a measurement

The last five lessons use four related tests. The test portion concerns a count taken from a whole. The test product compares a proposed answer with a product of two fractions. The last two tests use multiplication to check a division.

In measures, the proposed answer is a count of measuring lengths. Multiply that count by the size of a length. In shared, the proposed answer is the size of one share. Multiply it by the number of recipients. Try pointing at the unknown quantity in each of the two questions in Exercise 19.3.

Read the statement of testMeasure in Lesson 18. The symbol $`\leftrightarrow` means that either side implies the other. The proof checks both directions. This matters when a proposed answer uses smaller numbers than the first pair you obtained.

## Reading a proof

A statement after the word theorem ends at the assignment sign introducing its proof. The symbol $`\wedge` joins requirements that must all hold. A right arrow introduces a conclusion that depends on a hypothesis. The word decide asks Lean to compute a decision for a proposition. In this book omega handles whole-number constraints such as the two equations on the final cutting card. The command ac followed by an underscore and rfl rearranges factors using associativity and commutativity.

The last theorem, onlyPlan, gives a good place to stop. Read the right side first and put the three counts back on the cutting card. Then cover those counts and ask whether the conditions on the left allow another plan. Checking a sum answers the first question. The implication from left to right settles the second.

The models assume exact marks, equal pieces where specified and no loss of material in a cut. A real ribbon may fray. If a maker reserves extra ribbon for each knot, the cutting card needs a different equation. The proof deliberately leaves such changes to the person choosing the model.

# Subject index

Entries give chapter and section in reading order. In the print edition, the links give page numbers.

adding equal pieces · 11.1, 11.3

adding mixed numbers · 15.1

adding numerators · 11.1

adding unlike fractions · 13.1, 13.2

all parts chosen · 3.2

basket size · 16.1, 16.3

benchmarks · 9.1, 9.2, 9.3

blue columns · 17.1

bottom number · 2.1, 3.1, 5.1

bows, counting · 16.1

broken ruler · 5.3

checking by adding back · 12.1, 14.1, 15.2

checking by copies · 16.2, 18.2

common denominator · 10.1, 10.2, 10.5, 13.1, 13.2, 14.1

common group size · 7.1, 7.2

comparing fractions · 8.1, 8.2, 9.4, 10.2

complement · 12.2, 12.3

complete loops · 18.2

copies of one piece · 2.1, 2.2, 3.2

counting up to one · 12.2

covered and bare tiles · 12.2, 12.3

creases · 1.1, 2.3

cutting plan · 20.1

cutting without scraps · 20.3

denominators, matching · 8.1

denominator · 2.1, 2.2, 2.3

different wholes · 11.3

doubling the numerator · 9.2, 9.4

eighths · 11.1, 13.2, 14.3

equal parts · 1.1, 1.2, 1.3, 2.1

equal piles · 16.1, 16.2

equal seams · 15.3

equivalent fractions · 6.1, 6.2, 7.1

extra quarter · 20.1, 20.4

fifths of a yard · 14.3, 15.2

finding a starting point · 14.3

folding paper · 6.3, 9.1

folding · 1.1, 1.2, 1.3, 4.2

fourths · 2.1, 2.3, 4.1, 5.1

fraction bar · 2.1, 3.1

fraction between two others · 10.3, 10.5

fraction of a fraction · 17.1, 17.2

fraction of a set · 16.1, 20.2

frames around tiles · 7.1, 7.2

full groups · 5.1, 5.2, 5.4

gap between lengths · 14.2

gaps in a covering · 1.3

greater and less · 8.1, 8.2

grid product · 17.2

grids · 10.1, 10.2, 10.5

halfway flag · 9.1, 9.2, 9.4

halfway point · 4.2, 4.3

halves and thirds · 13.1

halves · 1.1, 1.2, 1.3

hop length · 4.1, 4.2, 4.3

impossible share · 16.2

improper fraction · 5.1

keeping the denominator · 11.1, 12.1

kite tails · 20.1, 20.4

landing marks · 10.4

landmarks · 4.2

leftover pieces · 5.1, 5.2, 5.4

leftovers · 7.2, 7.3

length of a share · 19.1

loop length · 18.1, 18.2

making an extra whole · 15.1, 15.4

matching kite tails · 13.3

matching pieces · 1.2, 2.2, 3.2

measuring by a fraction · 18.1, 18.2

missing denominator · 6.3, 8.3, 9.4

missing ticks · 4.3

mixed number · 5.1, 5.2, 5.4

more than one whole · 9.3, 9.4, 11.2, 13.2, 15.1

multiplying denominators · 13.1

multiplying fractions · 17.2

mystery lengths · 11.3, 15.4

naming the whole · 1.1, 1.3, 2.1, 5.1

narrow gate · 10.4

neighboring marks · 10.3, 10.5

number line · 4.1, 4.2, 4.3

numerators, matching · 8.2, 8.3

numerator · 3.1

one whole · 2.1, 3.2, 4.1, 5.1, 7.3, 9.3

ordering fractions · 8.3, 10.2

original amount · 16.1, 19.3

overlap · 15.3

packet size · 20.3

packing and unpacking · 5.2, 5.4

pairs of counts · 17.3

paper grid · 13.1

paper streamer · 15.3

piece size · 8.2

position and distance · 5.3

positive divisor · 18.2

quarters · 2.1

reading a fraction · 2.1, 3.1, 5.1

rearranging tiles · 3.1

regrouping · 7.1, 7.2, 7.3

remainder in new units · 18.2

ribbon lengths · 8.1, 8.2, 9.1

ribbon, two colors · 18.3

rows and columns · 10.1, 10.2

same whole · 6.1, 8.1

separate rolls · 20.3

sharing a fraction · 19.1, 19.2

simplest form · 7.2

simplifying · 7.2, 7.3

sliding a string · 5.3

smallest ruler · 10.4

splitting equal parts · 6.1, 6.2, 10.3

spool size · 18.3

strip of 24 boxes · 10.2, 10.5

striped rows · 17.1

subtracting equal pieces · 12.1

subtracting mixed numbers · 15.2, 15.4

subtracting unlike fractions · 14.1

table share · 19.1, 19.3

testing a quotient · 18.2

tick marks · 4.1, 4.2, 4.3

top number · 2.1, 3.1, 3.2, 3.3

trading one whole · 15.2, 15.4

turning a fraction over · 18.2

twelfths · 13.2, 14.1, 15.4

two different wholes · 20.2

two names for a sum · 11.3, 13.3

unequal parts · 1.1

unique cutting plan · 20.1, 20.4

unit fraction · 2.1, 2.2

whole objects · 16.2

yard as a unit · 18.1, 19.3, 20.2

yardstick · 14.1, 14.2, 14.3

zero difference · 14.2

zero on the number line · 4.1, 4.3

zero parts chosen · 3.2

zero shaded parts · 6.3, 8.3

-/
