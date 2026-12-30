import Std

set_option doc.verso true
set_option doc.verso.suggestions false
set_option warningAsError true

/-!
# Decimals and Percent

A season at the garden club

AItoBit Mathematics Series · Elementary · S6 · Working edition

# Preface

A splash from the watering can has washed the numbers off two garden labels. The club still has a few notes about the seeds. It wants to put the right numbers back before the garden show. Can you help?

There is a tray of new plants to look after first. Every few pages you will have a job in the garden. You might be reading a measuring stick, dividing a jug of water among pots or checking the sign over a seed stall. Take a guess before you calculate. When you get an answer, ask what it means for the plants.

## A place to start

You will need a pencil, a ruler and paper with squares. A handful of small counters will come in handy. If you have been working through these books in order, keep the paper strips from Fractions nearby.

Pick one thing to measure. A leaf, a pencil or the width of your notebook will do. Give it a name on the first line of your paper. Write down what you will use as a unit. Mark the ends of the thing on a strip. Keep the strip so that you and a friend can check your marks against each other later.

Make two spaces below the name. Leave room for a drawing in one and a number in the other. When a number seems surprising, go back to the drawing and point to the piece you counted.

## The season ahead

Start with the seed trays. Learn to read a label with a decimal point and to make a label of your own. A small zero in the wrong place can send a plant a long way along a window ledge.

Next, measure water and cut twine. Write the units beside the numbers. Try a calculation on paper, then check it with a picture or with an operation that takes you back to the start.

In the third part, meet the percent sign. Each time you see it, ask which amount stands for the whole. You will need this question again at the seed stall and near the water tank.

In the last part, open the garden records. You will see the difference between a number measured exactly in a puzzle and a shorter number chosen for a sign. Then it will be time to tackle the two damaged labels.

## For the person reading along

Ask the child to explain one mark in the picture before reading the proof. A useful next question is “What would have to be true for your answer to work?” Let the child try the check.

Each chapter has four problems. In print the worked solutions follow the set. In the web reader you can reveal a hint and keep the answer hidden. Chapter 18 also lets you experiment with the taps on a model tank.

The notebook after the lessons is for a reading partner or an older student. Its short references point to formal proofs in Lean 4. You can work through all the garden jobs with paper and pencil.
-/

/-!
# 1. A point on the label
-/

namespace S6.Places

/-!
The garden club is opening the greenhouse for spring. There are empty trays to wash, tiny seeds to sort and a new notebook on the bench. On the first page someone has drawn a tray with ten equal pockets in a row. Three pockets have seeds in them. Beside the drawing is a label, $`0.3`.

That little point in the label is a decimal point. Keep an eye on which side of it a digit sits. Let us find out what the label tells us.

## Ten pockets make one tray

Count one full tray as one whole. A single pocket is one of ten equal parts, or one tenth. A decimal is a way to write a number using places for whole units and parts of a unit. In our first labels the digit just to the right of the point counts tenths.

*Example 1.1.* Does $`0.3` describe the part of the first tray we have planted?

*Proof.* Touch the three planted pockets. They fill three of the ten equal places. That is $`\frac{3}{10}` of the tray. We have no whole tray planted yet. Put a zero before the point and a three in the tenths place. The label $`0.3` means three tenths. Say “zero point three” as you copy it into the notebook.

*Lean.* threePockets.
-/

def tenths (w t : Nat) := 10*w+t

theorem threePockets :
    3 < 10 ∧ tenths 0 3 = 3 ∧
    tenths 1 0 = 10 := by
  decide

/-!
*Example 1.2.* A shelf holds one fully planted tray and another with four planted pockets. How much tray space is planted?

*Proof.* The first tray gives one whole. The next gives four tenths. Write $`1.4` and read it as “one and four tenths.” Count the pockets to check. Ten in the first tray and four more make fourteen planted pockets.

*Lean.* shelf.
-/

theorem shelf :
    tenths 1 4 = 14 ∧ 10+4 = 14 ∧ 4 < 10 := by
  decide

/-!
Try it with a friend. Draw an empty tray each. Write a label and pass it across the bench. Let your friend draw the seeds to match your label, then check the drawing together.

## When a tray fills up

*Example 1.3.* The last pocket of a tray gets a seed. Should the label for that full tray be $`0.1` or $`1.0`?

*Proof.* A full tray has ten planted pockets. Put one in the whole place and zero in the tenths place. That gives $`1.0`. The other label, $`0.1`, would show just one planted pocket. Point to the digit one in each label. Its place matters.

*Lean.* fullTray.
-/

theorem fullTray :
    tenths 1 0 = 10 ∧ tenths 0 1 = 1 ∧
    tenths 1 0 ≠ tenths 0 1 := by
  decide

/-!
*Theorem 1.4.* On a label with one digit after the point, the number of tenths is ten times the whole number plus the last digit. Each count of tenths has just one such split into wholes and spare tenths.

*Proof.* Each whole tray holds ten pockets. Count by tens for the whole trays. Count by ones for the spare pockets. That gives the rule.

To go back, fill trays of ten until fewer than ten pockets remain. The count left fits in one digit. If a friend counted one more whole tray or even more, your spare pockets could never fill it. Your friend cannot have fewer whole trays either, for the same reason. With matching whole trays you must have matching spares.

*Lean.* fillTrays, oneSplit.
-/

theorem fillTrays (n : Nat) :
    n % 10 < 10 ∧ tenths (n / 10) (n % 10) = n :=
  ⟨Nat.mod_lt n (by decide),Nat.div_add_mod n 10⟩

theorem oneSplit (w t a b : Nat)
    (ht : t < 10) (hb : b < 10)
    (h : tenths w t = tenths a b) :
    w = a ∧ t = b := by
  unfold tenths at h
  omega

/-!
*Figure 1. A tray with ten pockets.*

Tap each planted pocket. How many full trays have you planted? Point to the digit that tells you.

## Exercises

*Exercise 1.1.* Plant seven pockets of an empty tray. Write the fraction and the decimal for the part planted.

*Hint.* Where will you put the seven?

*Solution 1.1.* Seven out of ten gives $`\frac{7}{10}`. Seven belongs in the tenths place. Write $`0.7`.

*Lean.* firstSeven.
-/

theorem firstSeven :
    tenths 0 7 = 7 ∧ 7 < tenths 1 0 := by
  decide

/-!
*Exercise 1.2.* The notebook says $`2.5` trays of beans. How many pockets of beans should you find?

*Hint.* Count the whole trays first.

*Solution 1.2.* Two whole trays give twenty pockets. Five more pockets make twenty-five. Read the label as two and five tenths.

*Lean.* beanTrays.
-/

theorem beanTrays :
    tenths 2 0 = 20 ∧ 20+5 = 25 ∧
    tenths 2 5 = 25 := by
  decide

/-!
*Exercise 1.3.* A water jug has ten equal steps up to one liter. The water reaches step nine from empty. Write the amount in liters.

*Hint.* Think of the liter as your whole.

*Solution 1.3.* Nine steps give nine tenths of a liter. The water is one step short of a full liter. Write $`0.9` liter.

*Lean.* jug.
-/

theorem jug :
    tenths 0 9 = 9 ∧ 9+1 = tenths 1 0 := by
  decide

/-!
*Exercise 1.4.* The labels on two shelves are $`3.2` and $`2.3` trays. A note says one shelf has thirty-two planted pockets. Which shelf? Explain the other label too.

*Hint.* Try reading both labels in pockets.

*Solution 1.4.* Three whole trays and two pockets make thirty-two. Choose $`3.2`. The other shelf has two whole trays and three pockets, or twenty-three pockets. Switching the digits changed the amount.

*Lean.* twoShelves.
-/

theorem twoShelves :
    tenths 3 2 = 32 ∧ tenths 2 3 = 23 ∧
    tenths 2 3 ≠ 32 ∧
    ∀ w t : Nat, t < 10 → tenths w t = 32 →
      w = 3 ∧ t = 2 := by
  refine ⟨rfl,rfl,by decide,?_⟩
  intro w t ht eq
  exact oneSplit w t 3 2 ht (by decide) eq

/-!
# 2. A map in little squares

The garden club wants a square flower bed. Draw the bed on squared paper. Make your map ten squares wide and ten squares tall. It will be easier to move flowers around on the map than to dig them up in the garden!

Use one color for each kind of flower. Before you start, put a finger on one tiny square. How much of the whole bed will it stand for?

## Give each square a name

*Example 2.1.* What decimal belongs to one square of the map?

*Proof.* Each of ten rows holds ten little squares. Ten tens make a hundred equal squares. One little square covers $`\frac{1}{100}` of the bed. We call that one hundredth.

The second digit to the right of the decimal point counts hundredths. One square fills no whole bed and no whole row. Write those two zeros first. Then put a one in the hundredths place. The result is $`0.01`.

*Lean.* singleSquare.
-/

def hundredths (w t h : Nat) :=
  10 * tenths w t + h

theorem singleSquare :
    10*10 = 100 ∧ hundredths 1 0 0 = 100 ∧
    hundredths 0 0 1 = 1 ∧ 1 < 10 := by
  decide

/-!
*Example 2.2.* Yellow flowers cover six little squares. Blue flowers cover six full rows. Make a label for each color.

*Proof.* Six little squares give six hundredths. Write $`0.06` for yellow. The zero just after the point holds the tenths place open. Say “zero point zero six.”

Six rows give sixty little squares. Write $`0.60` for blue. Read it as “sixty hundredths.” A quick way to check is to trace the rows one at a time. Ten, twenty, thirty, forty, fifty, sixty.

*Lean.* twoColors.
-/

theorem twoColors :
    hundredths 0 0 6 = 6 ∧
    hundredths 0 6 0 = 60 ∧
    6*10 = 60 ∧ 6 ≠ 60 ∧
    (List.range 6).map (fun i => (i+1)*10)
      = [10,20,30,40,50,60] := by
  decide

/-!
Draw these labels on the edge of your map. Let a partner cover the picture and use just the labels to make another map. You might have different patterns. Count the colored squares to decide whether your partner followed your directions.

## Which zero can go?

The zero before the point in $`0.06` helps us see that we have no whole bed. We keep that leading zero in our notebook. The zero at the far right of $`0.60` is a trailing zero.

*Theorem 2.3.* Starting with a decimal in tenths, you can put a zero at the end to write the same amount in hundredths.

*Proof.* Take every tenth you counted, including the tenths in full beds. Divide each tenth into ten equal squares. You now count ten times as many pieces. Each group of ten covers its old tenth exactly. You have no extra squares. That is what the new zero says. Nothing on the map moved.

*Lean.* rowTrade.
-/

theorem rowTrade (w t : Nat) :
    hundredths w t 0 = 10 * tenths w t ∧
    hundredths w t 0 = 100*w + 10*t := by
  unfold hundredths tenths
  omega

/-!
*Example 2.4.* Can we shorten $`0.60` to $`0.6`? Can we shorten $`0.06` the same way?

*Proof.* Six rows are six tenths. So $`0.60` and $`0.6` both cover sixty little squares. But $`0.06` covers only six. Dropping the zero between the point and the six would put the six in a different place. Imagine telling the gardener to buy a seed for every yellow square. The little zero is worth checking before you set out for the seed shop!

*Lean.* keepInside.
-/

theorem keepInside :
    hundredths 0 6 0 = 10 * tenths 0 6 ∧
    10 * tenths 0 6 = 60 ∧
    hundredths 0 0 6 ≠ 10 * tenths 0 6 := by
  decide

/-!
*Figure 2. Six squares or six rows.*

Trace one row of each map. Which label tells about six tenths of a bed?

## Exercises

*Exercise 2.1.* Color two rows and seven extra squares for daisies. What decimal shows their share of the bed?

*Hint.* Count tens and ones of little squares.

*Solution 2.1.* Two tens and seven ones give twenty-seven squares out of a hundred. Write $`0.27`.

*Lean.* daisies.
-/

theorem daisies :
    2*10+7 = 27 ∧ hundredths 0 2 7 = 27 := by
  decide

/-!
*Exercise 2.2.* Give two decimal labels for four full rows of pink flowers.

*Hint.* Use rows for one label and squares for the other.

*Solution 2.2.* Four rows give four tenths, or $`0.4`. The same rows hold forty squares, or forty hundredths. The second label is $`0.40`.

*Lean.* pink.
-/

theorem pink :
    tenths 0 4 = 4 ∧ hundredths 0 4 0 = 40 ∧
    10 * tenths 0 4 = 40 := by
  decide

/-!
*Exercise 2.3.* Which label means one whole bed and three extra squares, $`1.30` or $`1.03`?

*Hint.* Ask whether you have an extra row.

*Solution 2.3.* You have three extra squares and no extra row. Choose $`1.03` for a hundred and three squares. The other label would give a hundred and thirty.

*Lean.* extraSquares.
-/

theorem extraSquares :
    hundredths 1 0 3 = 103 ∧
    hundredths 1 3 0 = 130 ∧ 103 ≠ 130 := by
  decide

/-!
*Exercise 2.4.* I hid both digits after the point in a label smaller than one. They are the same digit. The map shows fifty-five colored squares. What is the label? Explain why no other repeated digit works.

*Hint.* Give the repeated digit a job in both places.

*Solution 2.4.* Each copy of a row and a single square makes eleven squares. Five such groups give fifty-five. The label is $`0.55`. Each different digit would give a different number of groups of eleven.

*Lean.* twinDigits.
-/

theorem twinDigits :
    hundredths 0 5 5 = 55 ∧
    ∀ d : Nat, hundredths 0 d d = 11*d ∧
      (hundredths 0 d d = 55 ↔ d = 5) := by
  refine ⟨rfl,?_⟩
  intro d
  unfold hundredths tenths
  omega

/-!
# 3. A close look at a meter

A sunflower seed has just opened. A white root curls out of the seed coat. Ada wants to draw it in her notebook and write down its length. She finds a meter stick in the shed. The root is so tiny that she has to bend down to see the marks beside it.

Look for a ruler with centimeters and millimeters. Find the little mark one millimeter from zero. How would you write that tiny length in meters?

## Zoom in on a stick

A meter is a unit of length. One meter has a hundred centimeters. Each centimeter has ten millimeters. When measuring, put one end of the object at the zero mark. Check where the other end reaches. Be gentle with living things. You can measure a drawing instead of moving a new root.

*Example 3.1.* How much of a meter is one millimeter?

*Proof.* Imagine a hundred little groups, each holding ten millimeters. A hundred tens make a thousand. So one millimeter is one thousandth of a meter.

The third place to the right of the decimal point counts thousandths. Write $`0.001` meter. There are zeros in the ones, tenths and hundredths places. Say “zero point zero zero one.”

*Lean.* meterStick.
-/

def thousandths (w t h m : Nat) :=
  10 * hundredths w t h + m

theorem meterStick :
    100*10 = 1000 ∧
    thousandths 1 0 0 0 = 1000 ∧
    thousandths 0 0 0 1 = 1 := by
  decide

/-!
*Example 3.2.* The drawing of the root measures fourteen millimeters. Write its length in meters.

*Proof.* Ten millimeters make one centimeter, a hundredth of a meter. Four millimeters are left. Use one in the hundredths place and four in the thousandths place. Write $`0.014` meter. Read the digits after the point in order, including that first zero.

*Lean.* rootDrawing.
-/

theorem rootDrawing :
    10+4 = 14 ∧ 4 < 10 ∧
    thousandths 0 0 1 4 = 14 := by
  decide

/-!
## What is each digit worth?

Draw four boxes in a row for whole meters, tenths, hundredths and thousandths. Put a point between the first two boxes. Copy a length from a plant label, one digit at a time. Can you give each box a name in millimeters too?

*Example 3.3.* A tall bean plant reaches $`1.202` meters. Do the two twos have the same job?

*Proof.* The first two counts tenths. Each tenth of a meter holds a hundred millimeters. Those two tenths give two hundred millimeters. The last two counts thousandths. That gives just two millimeters. There are no extra hundredths between them. With the whole meter, the plant measures $`1{,}202` millimeters.

*Lean.* tallBean.
-/

theorem tallBean :
    thousandths 0 1 0 0 = 100 ∧
    thousandths 0 2 0 0 = 200 ∧
    thousandths 0 0 0 2 = 2 ∧ 200 ≠ 2 ∧
    1000+200+2 = thousandths 1 2 0 2 := by
  decide

/-!
*Theorem 3.4.* For any label in meters with three places after the point, count a thousand millimeters for each whole meter, a hundred for each tenth, ten for each hundredth and one for each thousandth.

*Proof.* Begin with the whole meters. Trade each for ten tenths. Bring in any extra tenths on the label. Trade all those tenths for groups of ten hundredths. Bring in the extra hundredths. Finally trade each hundredth for ten millimeters and bring in the last digit.

A whole went through three trades, a tenth through two and a hundredth through one. The last digit needed no trade. That gives the four sizes in the rule.

*Lean.* stickPlaces.
-/

theorem stickPlaces (w t h m : Nat) :
    thousandths w t h m =
      1000*w + 100*t + 10*h + m := by
  unfold thousandths hundredths tenths
  omega

/-!
*Figure 3. A root beside a ruler.*

Count the little spaces from zero to the tip. Find a group of ten. How many millimeters come after it?

## Exercises

*Exercise 3.1.* A tiny seed is seven millimeters long. Write its length in meters.

*Hint.* Leave room for two places before the seven after the point.

*Solution 3.1.* Seven millimeters are seven thousandths of a meter. Write $`0.007` meter.

*Lean.* tinySeed.
-/

theorem tinySeed :
    thousandths 0 0 0 7 = 7 ∧ 7 < 10 := by
  decide

/-!
*Exercise 3.2.* A tag says $`0.350` meter. How many millimeters is this? Can you leave off the last zero?

*Hint.* Try counting whole centimeters.

*Solution 3.2.* Three hundred plus fifty gives three hundred fifty millimeters. That is thirty-five whole centimeters. Yes, $`0.35` meter gives the same length.

*Lean.* shorterTag.
-/

theorem shorterTag :
    thousandths 0 3 5 0 = 350 ∧
    hundredths 0 3 5 = 35 ∧
    35*10 = 350 ∧ 300+50 = 350 := by
  decide

/-!
*Exercise 3.3.* What digit sits in the hundredths place in $`2.086` meters? What length does that digit give?

*Hint.* Touch each place as you name it.

*Solution 3.3.* Skip the zero tenths. The eight counts hundredths. Its eight centimeters give eighty millimeters. The six adds six more millimeters after that.

*Lean.* secondPlace.
-/

theorem secondPlace :
    thousandths 0 0 8 0 = 80 ∧
    thousandths 2 0 8 6 = 2000+80+6 := by
  decide

/-!
*Exercise 3.4.* Rain smudged the three digits after the point on a seedling label. The number starts with zero. Its length is four hundred nine millimeters. Restore the missing digits. Can you prove there is only one way?

*Hint.* Group the millimeters into hundreds first.

*Solution 3.4.* Make four hundreds. Nine millimeters remain. They cannot make a group of ten. Write $`0.409` meter. Fewer hundreds would leave at least a hundred to show in the last two digits. More hundreds would be too long. Only zero tens and nine ones fit the rest.

*Lean.* rainLabel.
-/

theorem rainLabel :
    thousandths 0 4 0 9 = 409 ∧
    ∀ t h m : Nat, h < 10 → m < 10 →
      thousandths 0 t h m = 409 →
      t = 4 ∧ h = 0 ∧ m = 9 := by
  refine ⟨rfl,?_⟩
  intro t h m hh hm e
  rw [stickPlaces] at e
  omega

/-!
# 4. A line of plant markers

Three pots stand beside a straight path. Each pot has a tag showing how far it is from the gate. A visitor wants to draw the pots in the right order without going outside in the rain. Can the tags help?

Draw a number line. Start with zero at the gate. Put greater numbers farther to the right. Label the line in meters. Use the same distance for every step of the same size.

Try making a path with string along the edge of your desk. Cut tiny paper flags for the pots and slide them into position. When you tell a friend how you placed the flags, use the gate as your starting point each time.

## Find a place for each pot

*Example 4.1.* One tag reads $`0.6` meter. Another reads $`0.58` meter. Which pot is farther from the gate?

*Proof.* Draw just the stretch from $`0.50` to $`0.60`. We are looking closely at a short part of the path, so leave plenty of space on your page. Divide that stretch into ten equal steps of one hundredth of a meter each.

Start at fifty hundredths. Take eight steps to fifty-eight hundredths. Two more reach sixty hundredths. Six tenths is sixty hundredths. The pot at $`0.6` meter is farther. We write $`0.58 < 0.6`. Read the sign as “is less than.”

*Lean.* twoPots.
-/

theorem twoPots :
    hundredths 0 5 0 + 8 = hundredths 0 5 8 ∧
    hundredths 0 5 8 + 2 = hundredths 0 6 0 ∧
    8+2 = 10 ∧ 10 * tenths 0 6 = 60 ∧
    hundredths 0 5 8 < 10 * tenths 0 6 := by
  decide

/-!
*Example 4.2.* The last tag reads $`0.53` meter. In what order will a visitor pass the pots walking away from the gate?

*Proof.* Use the same line. Three steps from fifty hundredths bring us to fifty-three. Five more bring us to fifty-eight. Then come the last two steps to sixty. The order is $`0.53`, $`0.58`, $`0.6`.

*Lean.* threePots.
-/

theorem threePots :
    50+3 = 53 ∧ 53+5 = 58 ∧ 58+2 = 60 ∧
    hundredths 0 5 3 < hundredths 0 5 8 ∧
    hundredths 0 5 8 < 10 * tenths 0 6 := by
  decide

/-!
## Compare one place at a time

Line up the points when comparing two labels. Add trailing zeros if needed. Read the whole numbers first. If they match, look at tenths. If those match too, try hundredths, then thousandths. Stop at the first place where the values differ.

*Theorem 4.3.* If two labels in thousandths have different counts of whole hundredths, the one with more whole hundredths is greater, whatever the last digits are. More generally, the first difference between whole numbers or matching digit places decides the order.

*Proof.* Begin at the smaller count of hundredths. Even nine extra thousandths cannot reach the next hundredth. It takes ten to do that. The other label starts at least one hundredth farther along. Its own last digit can only keep it there or move it farther right.

The same trick works a place earlier. Nine extra hundredths cannot catch the next tenth. Even nine extra tenths cannot catch the next whole. When the earlier places match, both numbers start that part of the walk together. A larger last digit then takes more steps.

*Lean.* nextMark, firstDifference.
-/

theorem nextMark (x y u v : Nat)
    (h : x < y) (hu : u < 10) :
    10*x+u < 10*y+v := by
  omega

theorem firstDifference (w t h m a b d e : Nat)
    (ht : t < 10) (hh : h < 10) (hm : m < 10)
    (p : hundredths w t h < hundredths a b d ∨
      w < a ∨ (w = a ∧ t < b) ∨
      (w = a ∧ t = b ∧ h < d) ∨
      (w = a ∧ t = b ∧ h = d ∧ m < e)) :
    thousandths w t h m < thousandths a b d e := by
  unfold thousandths hundredths tenths at *
  omega

/-!
*Example 4.4.* Do $`1.09` meters and $`1.090` meters need two dots on a line?

*Proof.* The first label gives a hundred nine centimeters. Each centimeter has ten millimeters. Both labels give a thousand ninety millimeters. Put one dot on the line. Two names can share a point.

*Lean.* sameDot.
-/

theorem sameDot :
    hundredths 1 0 9 = 109 ∧
    thousandths 1 0 9 0 = 1090 ∧
    10 * hundredths 1 0 9 = thousandths 1 0 9 0 := by
  decide

/-!
*Figure 4. Three pots along a path.*

Walk your finger along the marks from left to right. Where is the pot at six tenths of a meter?

## Exercises

*Exercise 4.1.* Which is farther right, $`0.8` or $`0.79`? Explain why counting the digits can fool you.

*Hint.* Give both numbers two places after the point.

*Solution 4.1.* Eight tenths is eighty hundredths. That is one step beyond seventy-nine hundredths. The shorter label $`0.8` goes farther right.

*Lean.* longerLabel.
-/

theorem longerLabel :
    10 * tenths 0 8 = 80 ∧
    hundredths 0 7 9 + 1 = 80 ∧
    hundredths 0 7 9 < 10 * tenths 0 8 := by
  decide

/-!
*Exercise 4.2.* Put $`2.04`, $`1.99` and $`2.4` in order, least first.

*Hint.* Which whole number comes first?

*Solution 4.2.* One comes before two. For the last pair compare four hundredths with forty hundredths after the two. Write $`1.99 < 2.04 < 2.4`.

*Lean.* orderedTags.
-/

theorem orderedTags :
    1 < 2 ∧ 4 < 40 ∧
    hundredths 1 9 9 < hundredths 2 0 4 ∧
    hundredths 2 0 4 < 10 * tenths 2 4 := by
  decide

/-!
*Exercise 4.3.* Find a number between $`0.32` and $`0.33`.

*Hint.* Zoom in until you can see thousandths.

*Solution 4.3.* The end marks are at $`0.320` and $`0.330`. Five tiny steps from the first give $`0.325`. It fits between the marks.

*Lean.* betweenMarks.
-/

theorem betweenMarks :
    10 * hundredths 0 3 2 + 5 = thousandths 0 3 2 5 ∧
    320 < 325 ∧ 325 < 10 * hundredths 0 3 3 := by
  decide

/-!
*Exercise 4.4.* A covered tag is strictly between $`0.49` and $`0.51` meter. It has exactly two digits after the point. Find the only possible label. Would the same clue about distance be enough with three digits?

*Hint.* Count the marks inside the gap, leaving out the ends.

*Solution 4.4.* Between forty-nine and fifty-one hundredths only fifty hundredths fits. The label is $`0.50`. With three digits we could write $`0.499` or $`0.501`. Both are inside the gap. We would need another clue.

*Lean.* coveredTag.
-/

theorem coveredTag :
    (∀ k : Nat, 49 < k ∧ k < 51 ↔ k = 50) ∧
    hundredths 0 5 0 = 50 ∧
    10*49 < thousandths 0 4 9 9 ∧
    thousandths 0 4 9 9 < thousandths 0 5 0 1 ∧
    thousandths 0 5 0 1 < 10*51 := by
  refine ⟨?_,by decide⟩
  intro k
  omega

/-!
# 5. Close enough for a sign

A sign by the gate tells visitors about the tallest plants. The gardener keeps careful measurements in a notebook. On the sign she wants short, easy numbers. She still wants them as close as possible to the measurements.

Choosing the nearest number of a given kind is called rounding. Listen for the place you need. A request for the nearest meter is different from a request for the nearest tenth of a meter. Keep the original label nearby.

## Which way is closer?

*Example 5.1.* The corn measures $`1.8` meters. What should the sign say to the nearest whole meter?

*Proof.* Put a dot between one meter and two meters. Count in tenths. Eight steps back take us to one. Two steps forward take us to two. Two steps are fewer than eight. Write “about 2 meters” on the sign.

The word “about” reminds a reader that the plant might be a bit taller or shorter than the number shown. Leave the careful measurement in the notebook.

*Lean.* corn.
-/

def nearestTen (n : Nat) := (n+5) / 10

theorem corn :
    tenths 1 8 = 18 ∧ 10+8 = 18 ∧
    18+2 = 20 ∧ 2 < 8 ∧ nearestTen 18 = 2 := by
  decide

/-!
*Example 5.2.* The gardener measures a rose bush at $`1.23` meters. Round to the nearest tenth of a meter.

*Proof.* This time the two nearest tenth marks around the dot are $`1.2` and $`1.3`. Use hundredths to count the tiny steps between them. The dot sits at a hundred twenty-three hundredths. Three steps back reach a hundred twenty. Seven steps forward reach a hundred thirty. Choose $`1.2` meters.

*Lean.* rose.
-/

theorem rose :
    hundredths 1 2 3 = 123 ∧
    10 * tenths 1 2 + 3 = 123 ∧
    123+7 = 10 * tenths 1 3 ∧ 3 < 7 ∧
    nearestTen 123 = tenths 1 2 := by
  decide

/-!
Make a small sign of your own for the rose bush. Put the exact length on the back. Ask a partner to guess the measurement from the rounded length on the front. Would you give the sign or the notebook to someone who wanted to cut a stick to the exact height?

## What if the distances match?

When our number is exactly halfway, the club chooses the higher mark. We call this rounding ties up. Agree on the rule before you make a sign so that everybody handles a tie the same way.

*Example 5.3.* Round $`0.95` meter to the nearest tenth.

*Proof.* The mark $`0.9` is five hundredths below the dot. The mark $`1.0` is five hundredths above. That is a tie. Choose the higher mark. Ten tenths fill a whole, so the sign reads about $`1.0` meter.

*Lean.* tie.
-/

theorem tie :
    10 * tenths 0 9 + 5 = hundredths 0 9 5 ∧
    hundredths 0 9 5 + 5 = 10 * tenths 1 0 ∧
    nearestTen 95 = tenths 1 0 ∧
    tenths 1 0 = 10 := by
  decide

/-!
*Theorem 5.4.* When rounding away just one last digit, keep the earlier count for a last digit from zero through four. For five through nine take the next count.

*Proof.* A stretch between neighboring marks has ten tiny steps. The last digit tells how many steps you have taken from the lower mark. At four steps or fewer, six or more steps remain. At six steps or more, at most four remain. At five, both distances are five. Give that tie to the higher mark.

If you started right on a mark, the last digit is zero. Stay there. Try explaining the rule with ten squares on a strip of paper. Put a seed on each possible stopping place in turn.

*Lean.* roundingRule.
-/

theorem roundingRule (q r : Nat) (hr : r < 10) :
    (r ≤ 4 → 6 ≤ 10-r ∧ nearestTen (10*q+r) = q) ∧
    (r = 5 → 10-r = r ∧ nearestTen (10*q+r) = q+1) ∧
    (6 ≤ r → 10-r ≤ 4 ∧
      nearestTen (10*q+r) = q+1) := by
  unfold nearestTen
  omega

/-!
*Figure 5. A tie at the middle mark.*

Count from the red dot to each end. Which mark will the garden club choose?

## Exercises

*Exercise 5.1.* Round a height of $`2.4` meters to the nearest whole meter.

*Hint.* Count from both whole meters.

*Solution 5.1.* The dot is four tenths above two and six tenths below three. The nearer height is two meters.

*Lean.* nearerTwo.
-/

theorem nearerTwo :
    tenths 2 4 = 24 ∧ 20+4 = 24 ∧ 24+6 = 30 ∧
    4 < 6 ∧ nearestTen 24 = 2 := by
  decide

/-!
*Exercise 5.2.* Round $`0.378` meter to the nearest hundredth.

*Hint.* How many thousandths remain until the next hundredth?

*Solution 5.2.* The eight means eight steps beyond $`0.37`. Two steps remain to $`0.38`. Choose $`0.38` meter.

*Lean.* nearerHundredth.
-/

theorem nearerHundredth :
    thousandths 0 3 7 8 = 378 ∧
    370+8 = 378 ∧ 378+2 = 380 ∧
    nearestTen 378 = hundredths 0 3 8 := by
  decide

/-!
*Exercise 5.3.* A sign says $`1.7` meters. Could the plant measure exactly $`1.70` meters? Could it measure $`1.65` meters? The sign uses the nearest tenth.

*Hint.* Check for a tie.

*Solution 5.3.* Both are possible. The first is already at seven tenths beyond one. The second is halfway from $`1.6` to $`1.7`. A tie goes up.

*Lean.* twoReadings.
-/

theorem twoReadings :
    10 * tenths 1 7 = hundredths 1 7 0 ∧
    160+5 = 165 ∧ 165+5 = 170 ∧
    nearestTen 170 = 17 ∧ nearestTen 165 = 17 := by
  decide

/-!
*Exercise 5.4.* A plant rounds to $`2.0` meters to the nearest tenth. The notebook always gives two digits after the point. Find the smallest and largest possible readings.

*Hint.* Walk away from $`2.00` in both directions. Pay attention to the halfway marks.

*Solution 5.4.* At $`1.95` the tie takes us up to $`2.0`. Anything lower falls short. At $`2.05` the tie takes us up to $`2.1`. Stop one hundredth earlier at $`2.04`. Every reading from $`1.95` through $`2.04` works.

*Lean.* hiddenReadings.
-/

theorem hiddenReadings (n : Nat) :
    nearestTen 205 = 21 ∧
    (nearestTen n = 20 ↔ 195 ≤ n ∧ n ≤ 204) := by
  unfold nearestTen
  omega

end S6.Places

/-!
# 6. A little more water
-/

namespace S6.Calculate

/-!
## One jug, two pours

The garden club keeps a rain barrel beside the shed. Pia fills a jug from the barrel. Later she pours in a little more. The marks on the jug tell her how many liters of water she has.

Try drawing a page for her notebook. Make separate columns for ones, tenths and hundredths. Leave a narrow space for a decimal point between the ones and the tenths. Put a label at the top to remind you that both pours are in liters.

To play the part of a gardener, draw a little drop of water on a scrap of paper. Move the drop along the top of your page as you read a number. Pause above each column and say the name of the place. Which place will you visit first when you are ready to add? Which place will you read first when you tell a friend the answer?

*Example 6.1.* Pia pours 1.8 liters into an empty jug. Then she adds 0.47 liter. How much water is in the jug?

*Proof.* Write 1.8 as 1.80. Eight tenths is eighty hundredths. The zero gives you a spot above the seven in 0.47. Check that the two decimal points sit one above the other.

The first pour gives 180 hundredths of a liter. The second gives 47 hundredths. Add those counts.

$$`180+47=227`

Read 227 hundredths as two ones, two tenths and seven hundredths. There are 2.27 liters in the jug.

*Lean.* firstPour.
-/

theorem firstPour :
    (1.8 : Rat) = 1.80 ∧
    (1.8 : Rat) = 180 / 100 ∧
    (0.47 : Rat) = 47 / 100 ∧
    180 + 47 = 227 ∧
    (1.8 : Rat) + 0.47 = 2.27 := by
  decide +kernel

/-!
## Line up the units

*Theorem 6.2.* To add two decimals, count both in the same size pieces. Add the counts and give the answer in those pieces. You can change tenths to hundredths by counting ten hundredths for each tenth.

*Proof.* Picture two stacks of matching paper squares. Each square stands for one little piece of a liter. Slide the stacks together. The number of squares changes from two separate counts to one total. The size of a square stays the same.

If one stack uses tenths and you want hundredths, cut every tenth into ten equal pieces. You get ten times as many pieces. All the water they stand for is still there. Now you can count both stacks in hundredths.

*Lean.* matchedUnits, tenthsAndHundredths.
-/

theorem matchedUnits (a b unit : Rat) :
    a * unit + b * unit = (a + b) * unit := by
  rw [Rat.add_mul]

theorem tenthsAndHundredths (a b : Rat) :
    a / 10 = (10 * a) / 100 ∧
    a / 10 + b / 100 = (10 * a + b) / 100 := by
  grind

/-!
*Example 6.3.* Two little cans hold 0.68 liter and 0.57 liter. Find the total by adding one column at a time.

*Proof.* Start on the right. Eight hundredths and seven hundredths give fifteen hundredths. Trade ten of them for one tenth. Leave five hundredths in place.

Count the tenths. Six and five and the new one make twelve. Trade ten tenths for a whole liter. That leaves two tenths. Read the columns from the left.

$$`0.68+0.57=1.25`

*Lean.* twoTrades.
-/

theorem twoTrades :
    8 + 7 = 10 + 5 ∧ 6 + 5 + 1 = 10 + 2 ∧
    (0.15 : Rat) = 0.1 + 0.05 ∧
    (1.2 : Rat) = 1 + 0.2 ∧
    (0.68 : Rat) + 0.57 = 1.25 := by
  decide +kernel

/-!
*Example 6.4.* The rain gauge shows 0.306 inch on one day and 0.04 inch the next. What is the total?

*Proof.* Use thousandths. Four hundredths becomes forty thousandths. Write it as 0.040. Put the four under the zero in 0.306. The count is $`306+40=346` thousandths. The total is 0.346 inch.

*Lean.* twoRainfalls.
-/

theorem twoRainfalls :
    (0.04 : Rat) = 40 / 1000 ∧
    306 + 40 = 346 ∧
    (0.306 : Rat) + 0.04 = 0.346 := by
  decide +kernel

/-!
*Figure 6. Two pours in one jug.*

Trace each band of water to its number. Which digits belong together in the hundredths column?

## Exercises

*Exercise 6.1.* Join lengths of string measuring 2.4 meters and 0.35 meter end to end. How long is the whole line?

*Hint.* Give 2.4 a hundredths place.

*Solution 6.1.* Write 2.40. Add 240 hundredths and 35 hundredths to get 275 hundredths. The line is 2.75 meters long.

*Lean.* stringLine.
-/

theorem stringLine :
    (2.4 : Rat) = 2.40 ∧ 240 + 35 = 275 ∧
    (2.4 : Rat) + 0.35 = 2.75 := by
  decide +kernel

/-!
*Exercise 6.2.* Kai writes $`0.6+0.09=0.15`. Which two digits did he treat as if they had the same job?

*Hint.* Say the place of the six out loud.

*Solution 6.2.* Kai added six and nine as hundredths. The six means six tenths. That is sixty hundredths. Add nine hundredths to get 0.69.

*Lean.* mixedColumns.
-/

theorem mixedColumns :
    6 + 9 = 15 ∧ (0.6 : Rat) = 60 / 100 ∧
    (0.6 : Rat) + 0.09 = 0.69 ∧
    (0.6 : Rat) + 0.09 ≠ 0.15 := by
  decide +kernel

/-!
*Exercise 6.3.* A tray holds 1 liter. Will pours of 0.45 liter and 0.55 liter fill it exactly?

*Hint.* Check whether the total reaches one hundred hundredths.

*Solution 6.3.* Forty-five and fifty-five make one hundred. That is exactly one liter. The tray is full.

*Lean.* fullTray.
-/

theorem fullTray :
    45 + 55 = 100 ∧ (0.45 : Rat) + 0.55 = 1 := by
  decide +kernel

/-!
*Exercise 6.4.* Two damp labels both say 0.3 with a smudged digit after the three. Both smudges hide the same digit. The total is 0.74. Repair the labels.

*Hint.* Begin with thirty hundredths on each label. Share the extra hundredths equally.

*Solution 6.4.* Two thirties give sixty hundredths. Fourteen more reach 74. Seven on each label makes fourteen. Write 0.37 twice. Check that the two sevens give one new tenth and four hundredths.

*Lean.* dampLabels.
-/

theorem dampLabels (d : Nat) :
    ((30 + d) + (30 + d) = 74 ↔ d = 7) ∧
    60 + 14 = 74 ∧ 7 + 7 = 14 ∧
    (0.37 : Rat) + 0.37 = 0.74 := by
  constructor
  · omega
  · decide +kernel

/-!
# 7. How much is left?

## A cut in a length of twine

The bean plants are starting to climb. Ana ties each stem loosely to a pole. She keeps a length of soft twine in her apron pocket. Every time she cuts a piece, she writes down what she had and what she used.

Draw a line for a length of twine. Mark the cut with a little pair of scissors. Run your finger along the part that was cut off. Then run it along the part that remains. Try pointing to the starting length without missing either part.

*Example 7.1.* Ana has 2.75 meters of twine. She cuts off 1.32 meters. How much is left?

*Proof.* Write the two lengths with their decimal points lined up. Subtract five hundredths minus two hundredths to get three hundredths. Seven tenths minus three tenths gives four tenths. Two ones minus one leaves one.

$$`2.75-1.32=1.43`

Ana has 1.43 meters left. Put the two pieces back end to end to check. They make $`1.32+1.43=2.75` meters.

*Lean.* cutTwine.
-/

theorem cutTwine :
    5 - 2 = 3 ∧ 7 - 3 = 4 ∧ 2 - 1 = 1 ∧
    (2.75 : Rat) - 1.32 = 1.43 ∧
    (1.32 : Rat) + 1.43 = 2.75 := by
  decide +kernel

/-!
## Trade across a zero

Make three piles of paper slips. Write “one” on the big slips, “one tenth” on the middle ones and “one hundredth” on the smallest. Pick a friend to run a little trading desk. Tell your friend what slips you need each time you make a trade. Keep the slips you still have in front of you. Try the next question together.

*Example 7.2.* Start with 3 meters. Cut off 1.46 meters. Can you subtract when both decimal places in the top number are zero?

*Proof.* Write 3.00. You need six hundredths and see none. Look left. The tenths place has none either. Trade one whole for ten tenths. Keep two wholes.

Now trade one of the ten tenths for ten hundredths. You have two wholes, nine tenths and ten hundredths. This still makes three meters.

Take six hundredths from ten to leave four. Take four tenths from nine to leave five. Take one whole from two to leave one. That gives 1.54 meters.

*Lean.* tradeAcross.
-/

theorem tradeAcross :
    (3 : Rat) = 2 + 10 / 10 ∧
    (3 : Rat) = 2 + 9 / 10 + 10 / 100 ∧
    10 - 6 = 4 ∧ 9 - 4 = 5 ∧ 2 - 1 = 1 ∧
    (3 : Rat) - 1.46 = 1.54 := by
  decide +kernel

/-!
*Theorem 7.3.* For any length and any piece you can cut from it, the remainder is the number that adds to the cut piece to give the original length.

*Proof.* Lay the cut piece against the start of your drawing. The rest of the drawing shows the gap you need to fill. A piece shorter than that gap would leave space. A longer piece would go past the end. Only the remainder fits exactly. This gives a way to check subtraction by adding.

*Lean.* onlyRemainder.
-/

theorem onlyRemainder (start used rest : Rat) :
    (rest = start - used ↔ used + rest = start) ∧
    (rest < start - used ↔ used + rest < start) ∧
    (start - used < rest ↔ start < used + rest) := by
  grind

/-!
## Count up to find a gap

*Example 7.4.* Find $`4.02-3.98` without making any trades on paper.

*Proof.* Start at 3.98. A jump of 0.02 takes you to 4.00. A second jump of 0.02 gets you to 4.02. The two jumps together make 0.04. That is the gap. Check that adding 0.04 to 3.98 gets you all the way to 4.02.

*Lean.* twoShortJumps.
-/

theorem twoShortJumps :
    (3.98 : Rat) + 0.02 = 4 ∧
    (4 : Rat) + 0.02 = 4.02 ∧
    (0.02 : Rat) + 0.02 = 0.04 ∧
    (4.02 : Rat) - 3.98 = 0.04 ∧
    (3.98 : Rat) + 0.04 = 4.02 := by
  decide +kernel

/-!
*Figure 7. Two tiny jumps.*

Follow the bee from 3.98 to 4.02. Where does it land after the first jump? How far did it go in all?

## Exercises

*Exercise 7.1.* A bag holds 1.8 kilograms of soil. You use 0.65 kilogram. How much is left?

*Hint.* Write the starting weight in hundredths.

*Solution 7.1.* Start with 180 hundredths. Taking away 65 leaves 115 hundredths. The bag still holds 1.15 kilograms.

*Lean.* soilBag.
-/

theorem soilBag :
    (1.8 : Rat) = 180 / 100 ∧ 180 - 65 = 115 ∧
    (1.8 : Rat) - 0.65 = 1.15 := by
  decide +kernel

/-!
*Exercise 7.2.* A friend writes $`0.52-0.38=0.26`. Check by adding. Then fix the answer.

*Hint.* What amount should you get when you add the piece back?

*Solution 7.2.* Adding 0.26 to 0.38 gives 0.64. That is too much. From 38 hundredths, twelve more reach fifty and two more reach 52. The answer is 0.14.

*Lean.* tooLong.
-/

theorem tooLong :
    (0.38 : Rat) + 0.26 = 0.64 ∧
    (0.52 : Rat) < 0.64 ∧
    38 + 12 = 50 ∧ 50 + 2 = 52 ∧
    (0.52 : Rat) - 0.38 = 0.14 := by
  decide +kernel

/-!
*Exercise 7.3.* How much farther must a snail travel to reach 1 meter if it has gone 0.995 meter?

*Hint.* Think in thousandths.

*Solution 7.3.* One meter has one thousand thousandths. From 995 to one thousand is five. The snail has 0.005 meter to go.

*Lean.* snailWalk.
-/

theorem snailWalk :
    995 + 5 = 1000 ∧ (1 : Rat) - 0.995 = 0.005 := by
  decide +kernel

/-!
*Exercise 7.4.* Ana starts with 2 meters of twine. She cuts off two matching pieces. She has 0.70 meter left. How long was each piece? Show why no other length works.

*Hint.* Find the total used. Share the hundredths equally.

*Solution 7.4.* Subtract 0.70 from 2.00. That leaves 1.30 meters for both pieces. Split 130 hundredths into 65 and 65. Each piece was 0.65 meter. A shorter pair would use less than 1.30 meters. A longer pair would use more.

*Lean.* mirrorCuts.
-/

theorem mirrorCuts (x : Rat) :
    (2 : Rat) - 0.70 = 1.30 ∧
    (x + x + 0.70 = 2 ↔ x = 0.65) ∧
    (x < 0.65 → x + x < 1.30) ∧
    (0.65 < x → 1.30 < x + x) := by
  grind

/-!
# 8. Ten pots at a time

## A tray for ten

A small pot needs 0.036 liter of water. Mia puts ten pots on a tray. She wants to fill a watering can with just enough for one tray. Her brother is planning for ten trays. A tiny label on one pot can help them both.

Make a place chart on a long slip of paper. Start at tens and write the places down to thousandths. Mark the decimal point between ones and tenths. Put the digits of 0.036 on small cards. Line up each digit with its place.

Ask a friend to keep a finger on the decimal point so it stays put. Let each card take one step at a time. Read the new amount after each step. If a card moves off your chart, add another column to make room for it. Put a zero in any empty space between a digit and the point.

*Example 8.1.* How much water do ten pots need?

*Proof.* Read the three in 0.036. It means three hundredths. Ten copies give thirty hundredths. That makes three tenths. The six means six thousandths. Ten copies give sixty thousandths, or six hundredths.

Put those two amounts together. You get 0.36 liter for the tray. Watch the cards. The three and the six have each moved one place to the left.

*Lean.* oneTray.
-/

theorem oneTray :
    (0.03 : Rat) * 10 = 0.3 ∧
    (0.006 : Rat) * 10 = 0.06 ∧
    (0.3 : Rat) + 0.06 = 0.36 ∧
    (0.036 : Rat) * 10 = 0.36 := by
  decide +kernel

/-!
*Example 8.2.* How much water goes on ten trays? What if a greenhouse has a hundred full trays?

*Proof.* Ten trays of ten pots hold a hundred pots. Take ten copies of 0.36 liter. The three moves into ones. The six moves into tenths. That makes 3.6 liters.

A hundred trays hold a thousand pots. The next step gives 36 liters. Compare both answers with the label on one pot.

$$`0.036\times100=3.6`

$$`0.036\times1{,}000=36`

*Lean.* greenhouse.
-/

theorem greenhouse :
    10 * 10 = 100 ∧ 100 * 10 = 1000 ∧
    (0.36 : Rat) * 10 = 3.6 ∧
    (3.6 : Rat) * 10 = 36 ∧
    (0.036 : Rat) * 100 = 3.6 ∧
    (0.036 : Rat) * 1000 = 36 := by
  decide +kernel

/-!
## Go back by sharing

*Example 8.3.* Mia has 4.5 liters to share equally among a hundred seedlings. How much does each get?

*Proof.* Make ten trays of ten seedlings. Share 4.5 liters among the trays first. Each tray gets 0.45 liter. Share that among its ten seedlings. Each gets 0.045 liter.

The four started in ones. It went to tenths and then hundredths. The five went from tenths to hundredths to thousandths. Keep the zero in the tenths place. It tells you where the four belongs.

*Lean.* seedlingShare.
-/

theorem seedlingShare :
    (4.5 : Rat) / 10 = 0.45 ∧
    (0.45 : Rat) / 10 = 0.045 ∧
    (4.5 : Rat) / 100 = 0.045 ∧
    (0.045 : Rat) * 100 = 4.5 := by
  decide +kernel

/-!
## A rule for strings of zeros

A power of ten here means one followed by zeros. The number of zeros tells you how many factors of ten to use.

*Theorem 8.4.* Multiply by a power of ten by taking one step of times ten for each zero. Divide by that same power by taking one step of sharing into ten for each zero. This undoes the multiplication.

*Proof.* Each extra zero makes ten copies of the previous group. Multiply the previous count by ten to get the new count. To share, first give each old group its share. Then split each share among ten. Each new zero gives one more such step.

Taking ten copies and sharing them equally among ten gives back one copy. Undo the last step first. Keep undoing steps until you have the amount you started with.

*Lean.* tenSteps, undoSteps.
-/

theorem tenSteps (x : Rat) (n : Nat) :
    x * 10^(n+1) = x * 10^n * 10 ∧
    x / 10^(n+1) = x / 10^n / 10 := by
  rw [Rat.pow_succ]
  grind

theorem undoSteps (x : Rat) (n : Nat) :
    x * 10^n / 10^n = x := by
  apply Rat.mul_div_cancel
  induction n with
  | zero => decide +kernel
  | succ n ih =>
    rw [Rat.pow_succ]
    grind

/-!
*Figure 8. A place chart for watering day.*

Follow the three down the chart. Which way does it travel as the number of pots grows?

## Exercises

*Exercise 8.1.* Find $`2.07\times10`. Follow the seven.

*Hint.* Which place is just left of hundredths?

*Solution 8.1.* The seven moves to tenths. The two moves to tens. A zero holds the ones place. The answer is 20.7.

*Lean.* followSeven.
-/

theorem followSeven :
    (0.07 : Rat) * 10 = 0.7 ∧
    (2.07 : Rat) * 10 = 20.7 := by
  decide +kernel

/-!
*Exercise 8.2.* Share 38 kilograms of soil among a thousand little pots. How many kilograms go in one pot?

*Hint.* Try three rounds of sharing into ten.

*Solution 8.2.* The first round gives 3.8. The next gives 0.38. The last gives 0.038 kilogram per pot.

*Lean.* potShare.
-/

theorem potShare :
    (38 : Rat) / 10 = 3.8 ∧
    (3.8 : Rat) / 10 = 0.38 ∧
    (0.38 : Rat) / 10 = 0.038 ∧
    (38 : Rat) / 1000 = 0.038 := by
  decide +kernel

/-!
*Exercise 8.3.* Cam writes $`0.42\times10=0.420`. What happened?

*Hint.* Did the four change places?

*Solution 8.3.* The four stayed in tenths. Writing a zero at the end kept the value at 0.42. Move the four to ones and the two to tenths to get 4.2.

*Lean.* endingZero.
-/

theorem endingZero :
    (0.420 : Rat) = 0.42 ∧
    (0.42 : Rat) * 10 = 4.2 ∧
    (4.2 : Rat) ≠ 0.420 := by
  decide +kernel

/-!
*Exercise 8.4.* A secret number is multiplied by a hundred. The answer is divided by ten. The result is 6.3. What was the number?

*Hint.* Undo the last move first.

*Solution 8.4.* Multiply 6.3 by ten to get 63. Divide 63 by a hundred to get 0.63. Check by taking 0.63 to 63 and then to 6.3.

*Lean.* secretStart.
-/

theorem secretStart (x : Rat) :
    (6.3 : Rat) * 10 = 63 ∧
    (63 : Rat) / 100 = 0.63 ∧
    (x * 100 / 10 = 6.3 ↔ x = 0.63) := by
  grind

/-!
# 9. A patch of little squares

## A mat for the workbench

A square mat protects the bench while the club fills pots. Each side of the mat is one meter long. Its area is one square meter. Area tells how much flat space a shape covers.

Draw the mat on squared paper. Use ten little squares across and ten down. Label the top edge one meter. Label the left edge one meter too. Put a colored pencil at the top left corner. The club wants to mark a place for a tray.

As you draw, keep one finger on a side of the tray and another on a square inside it. Use the first finger to show a length. Use the second to show a piece of area.

*Example 9.1.* The tray is 0.4 meter across and 0.3 meter down. What area does it cover?

*Proof.* A step across one little square is a tenth of a meter. Count four steps across for the tray. Now count three steps down. Color the rectangle.

Each of three rows has four little squares. The tray covers twelve. The whole mat has ten rows of ten, or a hundred. Each little square is one hundredth of a square meter. Twelve little squares make 0.12 square meter.

$$`0.3\times0.4=0.12`

*Lean.* trayArea.
-/

theorem trayArea :
    10 * 10 = 100 ∧ 3 * 4 = 12 ∧
    (0.3 : Rat) = 3 / 10 ∧
    (0.4 : Rat) = 4 / 10 ∧
    (0.3 : Rat) * 0.4 = 12 / 100 ∧
    (12 : Rat) / 100 = 0.12 := by
  decide +kernel

/-!
*Example 9.2.* A longer tray measures 1.2 meters by 0.4 meter. How many square meters does it cover?

*Proof.* The tray sticks past one mat. Lay another beside it. Keep drawing squares the same size across the join. Twelve tenths along one side and four tenths along the other give twelve groups of four squares. That is 48 hundredths of a square meter.

$$`1.2\times0.4=0.48`

*Lean.* longerTray.
-/

theorem longerTray :
    (1.2 : Rat) > 1 ∧ (1.2 : Rat) = 12 / 10 ∧
    12 * 4 = 48 ∧
    (1.2 : Rat) * 0.4 = 0.48 := by
  decide +kernel

/-!
## Where does the point go?

The answer to a multiplication is called a product. The numbers you multiply are the factors. A decimal place is a place to the right of the point.

*Theorem 9.3.* To multiply two decimals, count their decimal places together. Multiply the whole number counts you see when you leave out the points. Put the total number of decimal places in the product. Use zeros if you need them.

*Proof.* Picture one side of a grid cut into the units of the first factor. Do the same on the other side with the units of the second. Each extra decimal place cuts a side’s pieces into ten. That gives ten times as many little boxes in a whole square.

Count how many boxes the rectangle covers by multiplying its two counts. To read the area, allow one decimal place for each round of cutting on either side. That is why you count the places together.

*Lean.* tenAreaScale, productPlaces.
-/

theorem tenAreaScale (m n : Nat) :
    (10 : Rat)^(m+n) = 10^m * 10^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.add_succ, Rat.pow_succ, ih, Rat.pow_succ]
    rw [Rat.mul_assoc]

theorem productPlaces (a b : Rat) (m n : Nat) :
    a / 10^m * (b / 10^n) =
      (a * b) / 10^(m + n) := by
  rw [tenAreaScale]
  grind

/-!
*Example 9.4.* Find $`0.06\times0.7`. What if there are too few digits for the places?

*Proof.* Multiply six by seven to get 42. The first factor has two decimal places. The second has one. We need three places. Write 42 as 042 in those places. The product is 0.042, or 42 thousandths.

*Lean.* leadingZero.
-/

theorem leadingZero :
    6 * 7 = 42 ∧ 2 + 1 = 3 ∧
    (0.06 : Rat) * 0.7 = 42 / 1000 ∧
    (42 : Rat) / 1000 = 0.042 := by
  decide +kernel

/-!
*Figure 9. A tray on the square mat.*

Count the little squares under the tray. How many of those same squares would cover the whole mat?

## Exercises

*Exercise 9.1.* Five tags each need 0.24 meter of cord. How much cord is needed?

*Hint.* Five is a whole number. How many places does it add to the count?

*Solution 9.1.* Multiply five by 24 to get 120. Only 0.24 has decimal places. Put in two to get 1.20 meters. You can also write 1.2 meters.

*Lean.* tagCord.
-/

theorem tagCord :
    5 * 24 = 120 ∧ (5 : Rat) * 0.24 = 1.20 ∧
    (1.20 : Rat) = 1.2 := by
  decide +kernel

/-!
*Exercise 9.2.* Find the area of a square lid with sides of 0.5 meter. Use the mat to check.

*Hint.* How many little squares are in each row? How many rows?

*Solution 9.2.* Five rows of five little squares give 25. The lid covers 25 hundredths of a square meter. The product is $`0.5\times0.5=0.25`.

*Lean.* squareLid.
-/

theorem squareLid :
    5 * 5 = 25 ∧ (0.5 : Rat) * 0.5 = 0.25 ∧
    (0.25 : Rat) = 25 / 100 := by
  decide +kernel

/-!
*Exercise 9.3.* Bo gets 4.8 for $`0.8\times0.6`. Explain how the grid can catch the mistake.

*Hint.* Could that rectangle stick out beyond the square mat?

*Solution 9.3.* Both sides are shorter than one meter. The rectangle fits inside one square meter. Eight rows of six cover 48 little squares. The answer is 0.48. The number 4.8 is ten times too big.

*Lean.* gridCheck.
-/

theorem gridCheck :
    (0.8 : Rat) < 1 ∧ (0.6 : Rat) < 1 ∧
    8 * 6 = 48 ∧ (0.8 : Rat) * 0.6 = 0.48 ∧
    (0.48 : Rat) < 1 ∧
    (0.48 : Rat) * 10 = 4.8 := by
  decide +kernel

/-!
*Exercise 9.4.* A small rectangle covers 0.18 square meter. One side is 0.3 meter. Find the other side. Could a different length work?

*Hint.* Arrange eighteen little squares into three equal rows.

*Solution 9.4.* Three rows need six squares each. Six tenths makes 0.6 meter. A shorter side covers less than eighteen squares. A longer side covers more. Only 0.6 meter works.

*Lean.* unknownSide.
-/

theorem unknownSide (x : Rat) :
    3 * 6 = 18 ∧
    (0.3 * x = 0.18 ↔ x = 0.6) ∧
    (x < 0.6 → 0.3 * x < 0.18) ∧
    (0.6 < x → 0.18 < 0.3 * x) := by
  constructor
  · decide
  · grind

/-!
# 10. A scoop for every pot

## Equal shares

There is a scoop in the garden shed with marks along its side. The club uses the scoop for potting soil. A question about soil can go two ways. You might know how many pots to fill and need the amount for each pot. You might know how much each pot takes and need the number of pots.

In a division, the number you divide by is the divisor. The answer is the quotient. Use a divisor greater than zero in these problems. Listen for what the quotient will count before you start.

Make a quick sketch of the pots or the scoop. Leave a blank line for your answer and put its name beside the line. Would you write “liters in each pot” or “number of scoops”? Read the question again with that name in mind. Try acting out the story with dry beans and a spoon. Make every spoonful level so the scoops all hold the same amount.

*Example 10.1.* Share 2.4 liters of soil equally among three pots. How much does each pot get?

*Proof.* Count the soil in tenths of a liter. There are 24 tenths. Share those among three pots. Each pot gets eight tenths, or 0.8 liter. Put the shares back together to check.

$$`2.4\div3=0.8 \qquad 3\times0.8=2.4`

*Lean.* potPortions.
-/

theorem potPortions :
    (2.4 : Rat) = 24 / 10 ∧ 3 * 8 = 24 ∧
    (2.4 : Rat) / 3 = 0.8 ∧
    (3 : Rat) * 0.8 = 2.4 := by
  decide +kernel

/-!
## How many scoops?

*Example 10.2.* Now you have 1.8 liters of soil. Each level scoop holds 0.3 liter. How many full scoops can you make?

*Proof.* Draw a row of eighteen little boxes. Each stands for one tenth of a liter. A scoop holds three boxes. Put a loop around each group of three. Count the loops. Six groups use all eighteen boxes.

In liters we asked for $`1.8\div0.3`. In tenths we asked for $`18\div3`. Both ways give six scoops. Check by multiplying six by 0.3. You get 1.8 liters.

*Lean.* sixScoops.
-/

theorem sixScoops :
    (1.8 : Rat) = 18 / 10 ∧
    (0.3 : Rat) = 3 / 10 ∧
    (1.8 : Rat) / 0.3 = 6 ∧
    (18 : Rat) / 3 = 6 ∧
    (6 : Rat) * 0.3 = 1.8 := by
  decide +kernel

/-!
*Theorem 10.3.* A division answer is right exactly when multiplying it by the divisor gives back the starting number. Multiply both the starting number and the divisor by the same positive power of ten and the answer stays the same.

*Proof.* Picture the answer as the number of scoops, including any part of a scoop. Multiply by the amount in one scoop to get the full amount. If your answer uses less or more than you started with, it cannot be right.

Now change both measurements from liters to tenths of a liter. Both counts become ten times as big. Each scoop still covers the same share of the pile. Try the product check. Multiply the old number of scoops by the new count for one scoop. You get ten times the old total, exactly the new count for the whole pile. Repeat this change for hundredths or thousandths.

*Lean.* checkProduct, scaleDivision.
-/

theorem checkProduct (total size q : Rat)
    (hs : size ≠ 0) :
    total / size = q ↔ q * size = total := by
  constructor
  · intro h
    rw [← h, Rat.div_mul_cancel hs]
  · intro h
    rw [← h, Rat.mul_div_cancel hs]

theorem scaleDivision (total size k : Rat)
    (hs : size ≠ 0) (hk : k ≠ 0) :
    total / size = (total * k) / (size * k) := by
  grind

/-!
*Example 10.4.* Find $`0.72\div0.06`.

*Proof.* The divisor has two decimal places. Multiply both numbers by a hundred. The question becomes $`72\div6`. The answer is twelve. To check, use the original divisor. Twelve groups of six hundredths give 72 hundredths, exactly 0.72.

*Lean.* dozenMeasures.
-/

theorem dozenMeasures :
    (0.72 : Rat) * 100 = 72 ∧
    (0.06 : Rat) * 100 = 6 ∧
    (72 : Rat) / 6 = 12 ∧
    (0.72 : Rat) / 0.06 = 12 ∧
    (12 : Rat) * 0.06 = 0.72 := by
  decide +kernel

/-!
## A share that keeps going

Three pots are waiting. You have exactly one liter to share. Try to write the amount for one pot using a short decimal. Then multiply your answer by three. Keep track of any water left in the jug.

*Example 10.5.* Try 0.3 liter and then 0.33 liter for each pot. Does either share empty the jug?

*Proof.* Three lots of 0.3 use 0.9 liter. The jug still holds 0.1 liter. Change that leftover tenth into ten hundredths. Give each pot three of them. Each pot now has 0.33 liter. Together they have 0.99 liter. There is still one hundredth of a liter in the jug.

*Lean.* threePots.

*Theorem 10.6.* The exact share is one third of a liter. No decimal with a last digit gives that share exactly.

*Proof.* Start by counting in whole liters. You have one liter, too little to give a whole liter to each pot.

Trade the leftover unit for ten of the next smaller size. Divide those ten pieces among three pots. Each pot gets three new pieces and one piece is left. You can repeat this trade every time. Each step adds another three after the point. Each step leaves exactly one piece of the new size.

Suppose someone stops at a particular place. Count all the water in units of that size. The count is three equal groups with one left. The next larger count that could split into three equal groups needs two more pieces. No whole number of units of this size per pot works.

The fraction $`\frac{1}{3}` says the exact amount in a short space. The decimal begins $`0.333` and the threes go on.

*Lean.* repeatingCount, noLastDigit.
-/

theorem threePots :
    (3 : Rat)*0.3 = 0.9 ∧
    (1 : Rat)-0.9 = 0.1 ∧
    (3 : Rat)*0.33 = 0.99 ∧
    (1 : Rat)-0.99 = 0.01 := by decide +kernel

def threes : Nat → Nat
  | 0 => 0
  | n+1 => 10*threes n + 3

theorem repeatingCount (n : Nat) :
    10^n = 3*threes n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.pow_succ, ih, threes]
    omega

theorem noLastDigit (n digits : Nat) :
    3*digits ≠ 10^n ∧
    3*(threes n+1) = 10^n+2 := by
  rw [repeatingCount n]
  omega

/-!
*Figure 10. One scoop covers three boxes.*

Point to the boxes for each scoop. Count the scoops and check how many tenths they hold altogether.

## Exercises

*Exercise 10.1.* Share 1.35 liters equally among five pots. Check the amount for one pot.

*Hint.* Try hundredths of a liter.

*Solution 10.1.* Share 135 hundredths among five. Each pot gets 27 hundredths. The answer is 0.27 liter. Five times 0.27 gives 1.35.

*Lean.* fivePots.
-/

theorem fivePots :
    5 * 27 = 135 ∧ (1.35 : Rat) / 5 = 0.27 ∧
    (5 : Rat) * 0.27 = 1.35 := by
  decide +kernel

/-!
*Exercise 10.2.* Ben changes $`3.6\div0.4` into $`3.6\div4`. His answer is 0.9. Show what went wrong.

*Hint.* Try his answer with the original divisor.

*Solution 10.2.* Multiplying 0.9 by 0.4 gives only 0.36. Ben changed just the divisor. Change both numbers. Now $`36\div4=9`. Check that $`9\times0.4=3.6`.

*Lean.* changedOne.
-/

theorem changedOne :
    (3.6 : Rat) / 4 = 0.9 ∧
    (0.9 : Rat) * 0.4 = 0.36 ∧
    (36 : Rat) / 4 = 9 ∧
    (3.6 : Rat) / 0.4 = 9 ∧
    (9 : Rat) * 0.4 = 3.6 := by
  decide +kernel

/-!
*Exercise 10.3.* How many lengths of 0.25 meter fit into 2 meters of cord?

*Hint.* How many hundredths make two wholes?

*Solution 10.3.* Two hundred hundredths make two wholes. Eight groups of 25 make 200. Eight lengths fit. The check is $`8\times0.25=2`.

*Lean.* quarterMeter.
-/

theorem quarterMeter :
    8 * 25 = 200 ∧ (2 : Rat) / 0.25 = 8 ∧
    (8 : Rat) * 0.25 = 2 := by
  decide +kernel

/-!
*Exercise 10.4.* A scoop holds 0.6 liter. There are 1.5 liters left. Kai says there are two full scoops. Lin says there are 2.5 scoops. Can both be right?

*Hint.* Find what remains after two full scoops. Compare it with one scoop.

*Solution 10.4.* Two full scoops use 1.2 liters. The 0.3 liter left fills half a scoop. Kai counted only full scoops. Lin counted all the soil. Check that 2.5 times 0.6 gives 1.5.

*Lean.* lastScoop.
-/

theorem lastScoop :
    (2 : Rat) * 0.6 = 1.2 ∧
    (1.5 : Rat) - 1.2 = 0.3 ∧
    (0.3 : Rat) < 0.6 ∧
    (0.3 : Rat) / 0.6 = 0.5 ∧
    (1.5 : Rat) / 0.6 = 2.5 ∧
    (2.5 : Rat) * 0.6 = 1.5 := by
  decide +kernel

end S6.Calculate

/-!
# 11. A tray of one hundred
-/

namespace S6.Hundreds

/-!
The garden club has a tray with ten rows of ten little cups. Each cup holds one bean seed. A pair of folded leaves pokes out of one cup. Another seed has pushed a loop of stem above the soil. The children agree to count a seed as sprouted as soon as they see any green.

Make a drawing of the tray on square paper. Keep the drawing for a week. Each morning you can add a dot for every new sprout.

## What does percent mean?

Percent means “per hundred.” To talk about a percent, choose your whole first. Think of that whole in one hundred equal parts. The sign $`\%` after a number tells us to count that many hundredths.

*Example 11.1.* Three full rows have sprouted. Seven more cups in the next row show green. So far $`37\%` of the seeds have sprouted.

*Proof.* Each full row has ten sprouts. Count ten, twenty, thirty. Now count seven more. We have 37 sprouts. The whole tray holds ten tens, or 100 seeds. Each seed counts for one hundredth of the tray.

$$`\frac{37}{100}=37\%`

Say this aloud as “thirty-seven percent of the seeds.” The last three words tell a listener what we counted.

*Lean.* greenLoops.
-/

abbrev Rate (p amount whole : Nat) : Prop :=
  0 < whole ∧ amount * 100 = p * whole

theorem greenLoops :
    10*10 = 100 ∧ 3*10+7 = 37 ∧
    Rate 37 (3*10+7) (10*10) := by
  decide +kernel

/-!
*Example 11.2.* On a tray of 100, no sprouts means $`0\%` have sprouted. If every seed sprouts, the count reaches $`100\%`.

*Proof.* Put a blank copy of the drawing beside one with a dot in every square. The first has zero dots out of a hundred. The other has a hundred out of a hundred. The dotted squares on that second drawing fill the whole tray.

*Lean.* twoTrays.
-/

theorem twoTrays :
    Rate 0 0 100 ∧ Rate 100 100 100 ∧
    0+100 = 100 := by
  decide +kernel

/-!
## A smaller tray

What if your tray has fewer than a hundred cups? You can make copies on paper. Be careful to copy the empty spaces too. Point to the whole in each drawing before you count sprouts.

*Theorem 11.3.* Suppose you have a tray with at least one cup. Any positive number of exact copies together will show the same percent of sprouted cups as the original.

*Proof.* The fraction of sprouted cups has the sprout count on top and the total number of cups on the bottom. Making copies multiplies both counts by the number of copies. That gives an equal fraction. It still names the same number of hundredths. You can also go back by grouping the copies into one set and reading just one tray.

*Lean.* copyTray.
-/

theorem copyTray (p a w k : Nat) (hw : 0 < w)
    (hk : 0 < k) :
    Rate p (k*a) (k*w) ↔ Rate p a w := by
  unfold Rate
  rw [Nat.mul_assoc k a, Nat.mul_left_comm p k]
  constructor
  · intro e
    exact ⟨hw, Nat.eq_of_mul_eq_mul_left hk e.2⟩
  · intro e
    exact ⟨Nat.mul_pos hk hw,
      congrArg (fun t => k*t) e.2⟩

/-!
*Example 11.4.* Eight seeds out of twenty have sprouted. That is $`40\%`.

*Proof.* Draw five copies of the small tray. Five twenties give a hundred cups. Circle eight cups in each copy. Count the circles by eights until you reach forty. So eight out of twenty is forty out of a hundred.

*Lean.* littleTray.
-/

theorem littleTray :
    5*20 = 100 ∧ 5*8 = 40 ∧ Rate 40 8 20 := by
  refine ⟨rfl,rfl,?_⟩
  apply (copyTray 40 8 20 5 (by decide)
    (by decide)).mp
  decide +kernel

/-!
*Figure 11. Green loops in the tray.*

Count the full rows of sprouts by tens. Where do you change to counting by ones? Point to the last cup that has a sprout.

## Exercises

*Exercise 11.1.* Draw a hundred square. Shade two rows of ten and four extra squares. What percent is shaded? What percent stays white?

*Hint.* Count to the end of the unfinished row first.

*Solution 11.1.* Two tens and four give 24 shaded squares. Six white squares finish the row. Seven full rows of white give 70 more. The two shares are $`24\%` shaded and $`76\%` white.

*Lean.* colorRows.
-/

theorem colorRows :
    2*10+4 = 24 ∧ 4+6 = 10 ∧ 6+7*10 = 76 ∧
    Rate 24 24 100 ∧ Rate 76 76 100 ∧
    24+76 = 100 := by
  decide +kernel

/-!
*Exercise 11.2.* A tag says that $`9\%` of 100 seeds are red. Kim draws nine full rows. Is her picture right?

*Hint.* Count the seeds in just one row of ten.

*Solution 11.2.* Nine full rows show 90 seeds, or $`90\%`. Kim needs nine seeds. She should stop one square before the end of her first row.

*Lean.* redTag.
-/

theorem redTag :
    9*10 = 90 ∧ Rate 90 90 100 ∧
    ¬ Rate 9 90 100 ∧ Rate 9 9 100 ∧
    9+1 = 10 := by
  decide +kernel

/-!
*Exercise 11.3.* Four of the club's ten watering cans are yellow. What percent are yellow?

*Hint.* How many copies will give 100 cans?

*Solution 11.3.* Draw ten groups of ten. Put four yellow cans in each group. The ten groups show forty yellow cans among a hundred. The answer is $`40\%`.

*Lean.* yellowCans.
-/

theorem yellowCans :
    10*10 = 100 ∧ 10*4 = 40 ∧
    Rate 40 40 100 ∧ Rate 40 4 10 := by
  decide +kernel

/-!
*Exercise 11.4.* All 100 cups hold either peas or beans. There are 14 more pea cups than bean cups. What percent hold peas?

*Hint.* Set the extra pea cups aside. Can you make pairs now?

*Solution 11.4.* Pair each remaining pea cup with a bean cup. The 86 cups make 43 pairs. Return the 14 extra pea cups. We have 57 pea cups and 43 bean cups. Peas fill $`57\%` of the tray.

*Lean.* peasAndBeans.
-/

theorem peasAndBeans :
    100-14 = 86 ∧ 2*43 = 86 ∧
    Rate 57 57 100 ∧
    ∀ p b : Nat, p+b = 100 → p = b+14 →
      p = 57 ∧ b = 43 := by
  refine ⟨rfl,rfl,by decide,?_⟩
  intro p b total extra
  omega

/-!
# 12. Three names for a share

The children hang a string between two poles to mark the length of a new bed. A wooden peg slides along the string. The left end means none of the bed is ready. The right end means all of it is ready.

Your job is to label the peg. One helper likes fractions, one keeps a decimal record and one wants to know the percent. Imagine writing three labels and tying them to the very same peg.

Try making a model with yarn and two pieces of tape. Fasten the yarn to a table. Fold a paper strip the same length as the space between the pieces of tape. You can use the folds to place the peg. Keep one end of the paper at the left edge of your model.

## From a fraction to hundredths

*Example 12.1.* The peg stands three quarters of the way along the string. Its labels are $`\frac{3}{4}`, $`0.75` and $`75\%`.

*Proof.* Mark the string in four equal sections. Give each section 25 little spaces. Count to the ends of the sections. You reach 25, 50, 75 and 100.

The third mark comes after 75 of the 100 spaces. Read that as 75 hundredths. Seven tenths and five hundredths make the decimal $`0.75`. The percent label counts the hundredths straight away.

$$`\frac{3}{4}=\frac{75}{100}=0.75=75\%`

*Lean.* threeLabels.
-/

abbrev Decimal (a b digits places : Nat) : Prop :=
  0 < b ∧ a * 10^places = digits * b

theorem threeLabels :
    4*25 = 100 ∧ 3*25 = 75 ∧
    7*10+5 = 75 ∧ Decimal 3 4 75 2 ∧
    Rate 75 3 4 := by
  decide +kernel

/-!
*Theorem 12.2.* If you can multiply the bottom number of a fraction by a whole number to get 100, multiply the top by that same number. The new top gives the count of hundredths for both the decimal and the percent.

*Proof.* Cut each original piece into the chosen number of equal little pieces. A whole now has a hundred little pieces. Count them in the share you started with. Each piece you had gives that many little pieces, so you multiply the old top by the chosen number. Write this count in hundredths for the decimal. Put the percent sign after the count for the percent label.

*Lean.* toHundred.
-/

theorem toHundred (a b k : Nat) (h : 0 < b)
    (e : b*k = 100) :
    Decimal a b (a*k) 2 ∧ Rate (a*k) a b := by
  have eq : a*100 = a*k*b := by
    rw [← e, Nat.mul_assoc, Nat.mul_comm b k]
  exact ⟨⟨h,eq⟩,⟨h,eq⟩⟩

/-!
## Mind the little zero

*Example 12.3.* A seed packet marked $`0.6` full has $`60\%` left. One marked $`0.06` full has $`6\%` left.

*Proof.* Say the first decimal as six tenths. Give each tenth ten small spaces. Six tenths occupy sixty spaces, so we can write $`0.60`. In the second decimal, the tenths place is empty. Six hundredths occupy only six spaces. The zero between the point and the six matters.

*Lean.* sixOrSixty.
-/

theorem sixOrSixty :
    Decimal 6 10 6 1 ∧ Decimal 6 10 60 2 ∧
    Rate 60 6 10 ∧ Decimal 6 100 6 2 ∧
    Rate 6 6 100 ∧ 6*10 = 60 ∧ 6 < 60 := by
  decide +kernel

/-!
*Example 12.4.* One eighth of the bed is $`0.125` of the bed, or $`12.5\%`.

*Proof.* Mark a thousand tiny spaces instead. Eight groups of 125 fill the string. One group gives 125 thousandths. Ten tiny spaces make one hundredth, so 120 spaces give twelve hundredths. The five left over make half of another hundredth. That is twelve and a half percent.

*Lean.* oneEighth.
-/

abbrev TenthsPercent (t a b : Nat) : Prop :=
  0 < b ∧ a*100*10 = t*b

theorem oneEighth :
    8*125 = 1000 ∧ Decimal 1 8 125 3 ∧
    12*10+5 = 125 ∧ 5*2 = 10 ∧
    TenthsPercent 125 1 8 := by
  decide +kernel

/-!
*Figure 12. Three labels for one peg.*

Follow each string down to the peg. Count the sections from zero to the peg. How many little spaces does each section stand for?

## Exercises

*Exercise 12.1.* Four fifths of a path is swept. Make a decimal label and a percent label.

*Hint.* Count by twenties to one hundred.

*Solution 12.1.* Five twenties fill the path. Four twenties give eighty. Tie on $`0.80` and $`80\%`. The shorter decimal $`0.8` works too.

*Lean.* sweptPath.
-/

theorem sweptPath :
    5*20 = 100 ∧ 4*20 = 80 ∧ Decimal 4 5 80 2 ∧
    Rate 80 4 5 ∧ Decimal 4 5 8 1 := by
  decide +kernel

/-!
*Exercise 12.2.* Write $`35\%` as a decimal and a fraction with a bottom number smaller than 100.

*Hint.* Put five hundredths in each bundle.

*Solution 12.2.* The decimal is $`0.35`. The share has seven bundles of five. The whole has twenty such bundles. That gives $`\frac{7}{20}`.

*Lean.* sevenBundles.
-/

theorem sevenBundles :
    7*5 = 35 ∧ 20*5 = 100 ∧
    Rate 35 7 20 ∧ Decimal 7 20 35 2 := by
  decide +kernel

/-!
*Exercise 12.3.* A friend puts three cards at one spot. They read $`0.4`, $`\frac{2}{5}` and $`4\%`. Which card should move, and which way?

*Hint.* Give each card a name in hundredths.

*Solution 12.3.* Four tenths and two fifths both mean forty hundredths. Four percent means four hundredths. Move that card left toward zero.

*Lean.* cardSpot.
-/

theorem cardSpot :
    Decimal 2 5 4 1 ∧ Rate 40 2 5 ∧
    Rate 4 4 100 ∧ 4 < 40 := by
  decide +kernel

/-!
*Exercise 12.4.* A label reads $`0.3` followed by one hidden digit. The peg lies halfway between $`30\%` and $`40\%`. Find the digit and write the peg's fraction in twentieths.

*Hint.* Count the little spaces between the two percent marks. Split that distance in half.

*Solution 12.4.* Half of ten spaces is five. Start at thirty and go five spaces. The peg is at $`35\%`, or $`0.35`. The digit is five. Each twentieth is five hundredths, so the peg stands at seven twentieths.

*Lean.* halfwayPeg.
-/

theorem halfwayPeg :
    2*5 = 40-30 ∧ Decimal 7 20 35 2 ∧
    Rate 35 7 20 ∧ Rate 5 1 20 ∧
    ∀ d : Nat, 30+d+d = 40 → d = 5 := by
  refine ⟨rfl,by decide,by decide,by decide,?_⟩
  intro d h
  omega

/-!
# 13. How many shall we plant?

The garden club has a plan for the spring beds. A sign might say “Use $`25\%` of the pots for herbs.” When the pots arrive, you have to turn the plan into a count. Imagine the sign stays in place from one week to the next. The delivery driver might bring a different number of pots each time. How many pots should go on the herb table?

Keep two cards handy. On one card write the whole amount with its unit. On the other write the percent you want. Leave room below for the answer and its unit.

## Handy shares

*Example 13.1.* There are 48 pots. Half of them, or $`50\%`, is 24 pots. A quarter, or $`25\%`, is 12 pots.

*Proof.* Split a hundred square down the middle. Each side has 50 squares. Split each of those sides in half again. Each new piece has 25 squares.

Give the pots the same treatment. Two equal groups of 24 make 48. Two groups of 12 make 24. So you can set aside twelve pots for the herbs.

*Lean.* herbPots.
-/

theorem herbPots :
    Rate 50 1 2 ∧ Rate 25 1 4 ∧
    2*24 = 48 ∧ 2*12 = 24 ∧
    Rate 50 24 48 ∧ Rate 25 12 48 := by
  decide +kernel

/-!
*Example 13.2.* The club will plant $`35\%` of 60 bulbs near the gate. That comes to 21 bulbs.

*Proof.* Make ten equal piles. Each has six bulbs. A pile is one tenth of the bulbs, or $`10\%`. Put three piles near the gate. Those 18 bulbs give $`30\%`.

For another $`5\%`, halve one more pile. Move three bulbs to the gate. We have used $`30\%` and $`5\%` of the same collection.

$$`18+3=21`

*Lean.* gateBulbs.
-/

theorem gateBulbs :
    10*6 = 60 ∧ Rate 10 6 60 ∧
    3*6 = 18 ∧ Rate 30 18 60 ∧
    2*3 = 6 ∧ Rate 5 3 60 ∧ 30+5 = 35 ∧
    18+3 = 21 ∧ Rate 35 21 60 := by
  decide +kernel

/-!
## A method for whole percent counts

*Theorem 13.3.* To find a whole number percent of a positive amount, split the amount into one hundred equal shares. Multiply the size of one share by the percent count.

*Proof.* Each share is one hundredth of the whole. One share gives one percent. Put as many of these shares together as the percent asks for. The total size is the number of shares times the size of each.

A share can be small. Choose a unit fine enough to measure it. Or do the multiplication first and divide by 100 at the end. Picture a hundred copies of your answer. For each share in the answer, the copies give a hundred shares, one full amount.

*Lean.* smallShares.
-/

theorem smallShares (p u : Nat) (h : 0 < u) :
    Rate p (p*u) (100*u) ∧
    100*(p*u) = p*(100*u) := by
  have e : 100*(p*u) = p*(100*u) :=
    Nat.mul_left_comm _ _ _
  constructor
  · refine ⟨Nat.mul_pos (by decide) h,?_⟩
    rw [Nat.mul_comm (p*u),e]
  · exact e

/-!
*Example 13.4.* A watering can holds 300 milliliters. Pour out $`17\%` of a full can. How much water goes into the pot?

*Proof.* One hundred equal shares of the water give three milliliters each. Take seventeen shares. Ten shares give 30 milliliters. Seven more give 21. The pot gets 51 milliliters.

*Lean.* pourWater.
-/

theorem pourWater :
    100*3 = 300 ∧ 10*3 = 30 ∧ 7*3 = 21 ∧
    30+21 = 51 ∧ Rate 17 51 300 := by
  exact ⟨rfl,rfl,rfl,rfl,
    (smallShares 17 3 (by decide)).1⟩

/-!
*Figure 13. Three piles and a half.*

Cover the three gold bulbs. What percent of the bulbs are green? Uncover the gold bulbs and count all the colored ones.

## Exercises

*Exercise 13.1.* The club has 80 stakes. Use $`75\%` to support tomato plants. How many stakes will you use?

*Hint.* Think of three quarters.

*Solution 13.1.* Four groups of 20 give 80. Take three groups. Those 60 stakes make three quarters, or $`75\%`, of the supply.

*Lean.* tomatoStakes.
-/

theorem tomatoStakes :
    Rate 75 3 4 ∧ 4*20 = 80 ∧ 3*20 = 60 ∧
    Rate 75 60 80 := by
  decide +kernel

/-!
*Exercise 13.2.* Ali says $`10\%` of 45 meters of hose must be 4 meters, because only four full meters will fit in each of ten equal coils. Find the exact length.

*Hint.* Share the leftover meters too.

*Solution 13.2.* Ten lots of four meters use forty meters. The five left over give half a meter to each coil. Each gets $`4.5` meters. Check with centimeters. We shared 4,500 centimeters into ten lots of 450.

*Lean.* hoseCoils.
-/

theorem hoseCoils :
    45-10*4 = 5 ∧ 2*5 = 10 ∧
    45*100 = 4500 ∧ 10*450 = 4500 ∧
    Decimal 450 100 45 1 ∧ Rate 10 450 4500 ∧
    ¬ Rate 10 4 45 := by
  decide +kernel

/-!
*Exercise 13.3.* The club gives away $`12\%` of 75 seed packets. How many packets is that?

*Hint.* Multiply first. How many hundreds are in the product?

*Solution 13.3.* Ten lots of 75 give 750. Two more lots give 150. The product is 900. Divide by 100 to get nine packets.

*Lean.* gifts.
-/

theorem gifts :
    10*75 = 750 ∧ 2*75 = 150 ∧
    12*75 = 900 ∧ 9*100 = 900 ∧
    Rate 12 9 75 := by
  decide +kernel

/-!
*Exercise 13.4.* Pick one prize for the club. Would you rather have $`30\%` of a box of 40 bulbs or $`20\%` of a box of 60 bulbs? Can you decide without opening either box?

*Hint.* Compare three tenths of the first box with two tenths of the second.

*Solution 13.4.* A tenth of 40 is four. For $`30\%`, take three groups of four. A tenth of 60 is six. Two groups of six give the same twelve bulbs. Either prize brings the same number.

*Lean.* equalPrizes.
-/

theorem equalPrizes :
    Rate 10 4 40 ∧ Rate 10 6 60 ∧
    3*4 = 12 ∧ 2*6 = 12 ∧
    Rate 30 12 40 ∧ Rate 20 12 60 := by
  decide +kernel

/-!
# 14. Which number means the whole?

The club secretary keeps a notebook with two numbers on each line. One tells how many jobs the children planned. The other tells how many jobs they finished. Today she wants to add a third number, the percent of the plan they finished.

Try reading a line out loud. Use the words “out of” or “compared with.” Point to the number that will stand for $`100\%`. Put a little ring around it before you start to work.

## Name the share

*Example 14.1.* The plan was to label 30 trees. Nine have labels. What percent of the plan is done?

*Proof.* The whole is 30 trees. The share with labels is $`\frac{9}{30}`. Bundle the trees in threes. There are ten bundles in all and we can make three bundles from the labeled trees. We have finished three tenths of the job.

$$`\frac{9}{30}=\frac{3}{10}=\frac{30}{100}=30\%`

*Lean.* treeLabels.
-/

theorem treeLabels :
    10*3 = 30 ∧ 3*3 = 9 ∧
    Rate 30 3 10 ∧ Rate 30 9 30 := by
  decide +kernel

/-!
*Theorem 14.2.* Choose a whole greater than zero. A proposed percent count is right exactly when that count times the whole equals one hundred times the amount you are comparing. Two different counts cannot both pass this check.

*Proof.* Think of the whole as a strip with a hundred equal spaces. The amount covers the proposed number of spaces if the answer is right. Make a hundred copies of the amount. A hundred copies of each space give one whole strip. So the copies together measure the proposed number of strips.

You can run the check backward. Cut that many strips into hundredths. Share the pieces among a hundred copies equally. Each copy gets one space from every strip. And if you change the number of strips, you change the total length, since each strip has some length.

*Lean.* checkCount, onlyCount.
-/

theorem checkCount (p a w : Nat) (h : 0 < w) :
    Rate p a w ↔ p*w = 100*a := by
  unfold Rate
  rw [Nat.mul_comm 100 a]
  exact ⟨fun e => e.2.symm,fun e => ⟨h,e.symm⟩⟩

theorem onlyCount (p q a w : Nat)
    (hp : Rate p a w) (hq : Rate q a w) :
    p = q := by
  apply Nat.eq_of_mul_eq_mul_right hp.1
  exact hp.2.symm.trans hq.2

/-!
## Past the goal

*Example 14.3.* We hoped to fill 16 pots. We filled 24. We reached $`150\%` of our goal.

*Proof.* Set eight pots on each shelf. Two full shelves give 16 pots. Together they stand for the whole goal, or $`100\%`. The eight extra pots fill a third shelf. That shelf alone holds half the goal, or $`50\%`.

Count all three shelves. We have 24 pots. Add the percent for the third shelf to the percent for the first two.

*Lean.* potGoal.
-/

theorem potGoal :
    2*8 = 16 ∧ 16+8 = 24 ∧ Rate 100 16 16 ∧
    Rate 50 8 16 ∧ 100+50 = 150 ∧
    Rate 150 24 16 ∧ 150 > 100 := by
  decide +kernel

/-!
*Example 14.4.* One team planted 20 trees and another planted 25. The first count is $`80\%` of the second. The second count is $`125\%` of the first.

*Proof.* Use groups of five. Against the second team we have four groups out of five. Against the first team we have five groups for every four. Circle the new whole each time.

$$`\frac{20}{25}=\frac{4}{5} \qquad \frac{25}{20}=\frac{5}{4}`

*Lean.* switchTeams.
-/

theorem switchTeams :
    4*5 = 20 ∧ 5*5 = 25 ∧
    Rate 80 4 5 ∧ Rate 80 20 25 ∧
    Rate 125 5 4 ∧ Rate 125 25 20 := by
  decide +kernel

/-!
*Figure 14. A shelf beyond the goal.*

Find the two shelves that make the goal. Cover one shelf with your hand. What percent of the goal does each shelf hold?

## Exercises

*Exercise 14.1.* Six of fifteen visitors choose a packet of dill. What percent is that?

*Hint.* Find a group size that fits both six and fifteen.

*Solution 14.1.* Make groups of three. Two groups choose dill out of five groups in all. Two fifths gives forty hundredths, so $`40\%` choose dill.

*Lean.* dillChoice.
-/

theorem dillChoice :
    2*3 = 6 ∧ 5*3 = 15 ∧
    Rate 40 2 5 ∧ Rate 40 6 15 := by
  decide +kernel

/-!
*Exercise 14.2.* A goal was ten baskets. We picked thirteen. Sam writes $`30\%` of the goal. What did Sam count? Fix the record.

*Hint.* Find the three baskets Sam had in mind.

*Solution 14.2.* Three baskets beyond the goal give $`30\%` of the goal. Sam forgot the first ten baskets. The full thirteen give $`130\%`.

*Lean.* basketRecord.
-/

theorem basketRecord :
    13-10 = 3 ∧ Rate 30 3 10 ∧
    ¬ Rate 30 13 10 ∧ Rate 130 13 10 := by
  decide +kernel

/-!
*Exercise 14.3.* Three of eight plots have mint. What percent is that? A half percent is allowed.

*Hint.* One eighth is twelve and a half percent.

*Solution 14.3.* Add three lots of twelve and a half. The first two make 25. Add another twelve and a half for $`37.5\%`.

*Lean.* mintPlots.
-/

theorem mintPlots :
    TenthsPercent 125 1 8 ∧
    125+125 = 250 ∧ 250+125 = 375 ∧
    TenthsPercent 375 3 8 := by
  decide +kernel

/-!
*Exercise 14.4.* Nine of ten seeds sprout in a small tray. Six of twenty sprout in a big tray. Pat puts the answer halfway between $`90\%` and $`30\%`. Does that work for both trays together?

*Hint.* Count every seed once. Which tray gets more chances to add a sprout?

*Solution 14.4.* The big tray holds twice as many seeds. Together there are 15 sprouts among 30 seeds, exactly $`50\%`. Pat's halfway answer is $`60\%`. It gives the two trays equal say even though the big tray has more seeds.

*Lean.* bothTrays.
-/

theorem bothTrays :
    Rate 90 9 10 ∧ Rate 30 6 20 ∧
    20 = 2*10 ∧ 9+6 = 15 ∧ 10+20 = 30 ∧
    Rate 50 15 30 ∧ 2*60 = 90+30 ∧
    ¬ Rate 60 15 30 := by
  decide +kernel

/-!
# 15. Find the missing whole

It is time to count the pots in the greenhouse. The door is locked, and the club notebook is in the shed. All we have is a note about the pots on the sunny shelf. Can we find the total from a note about one shelf?

Sketch a long empty box for the whole. Put a question mark above it. Keep the count you know underneath the part it describes. Resist the urge to write that count over the entire box.

## Build the whole from a part

*Example 15.1.* Eighteen pots sit on the sunny shelf. That is $`60\%` of all the pots in the greenhouse. There are 30 pots in all.

*Proof.* Sixty out of a hundred is three fifths. Split the box into five equal sections. Draw a bracket under the first three. Those three sections together stand for 18 pots.

Six pots fit in each section. Trace the five sections with your finger. Count six, twelve, eighteen, twenty-four, thirty. Check that the first three still give eighteen.

*Lean.* sunnyShelf.
-/

theorem sunnyShelf :
    Rate 60 3 5 ∧ 3*6 = 18 ∧
    5*6 = 30 ∧ Rate 60 18 30 ∧ Rate 20 6 30 := by
  decide +kernel

/-!
*Example 15.2.* We found nine packets on a bench. A note says they are $`12\%` of the packet order. How many packets were ordered?

*Proof.* Twelve hundredths of the order give nine packets. Imagine a hundred copies of the bench. They show nine hundred packets. Since each bench holds twelve hundredths, those copies give twelve full orders.

Divide 900 by twelve. Ten lots of 75 give 750. Two more lots give 150. That makes 900. One order holds 75 packets. Notice that we never had to split a packet open to find one hundredth of the order.

*Lean.* packetOrder.
-/

theorem packetOrder :
    100*9 = 900 ∧ 10*75 = 750 ∧
    2*75 = 150 ∧ 12*75 = 900 ∧
    Rate 12 9 75 := by
  decide +kernel

/-!
## Is there just one answer?

*Theorem 15.3.* Choose a percent count that is a whole number above zero. If you know the amount it gives, only one whole can work. Multiply the known amount by a hundred and divide by the percent count.

*Proof.* Make one hundred copies of the known amount. Each hundredth that went into the amount now gives a whole. So you have as many wholes as the percent count. Split that total into this many equal groups to recover one whole. If two proposed wholes gave that same total, equal groups in the same number would have the same size.

*Lean.* recover, onlyWhole.
-/

theorem recover (p a w : Nat) (hp : 0 < p)
    (e : Rate p a w) : a*100 / p = w := by
  rw [e.2, Nat.mul_div_cancel_left _ hp]

theorem onlyWhole (p a u v : Nat) (hp : 0 < p)
    (hu : Rate p a u) (hv : Rate p a v) :
    u = v :=
  (recover p a u hp hu).symm.trans
    (recover p a v hp hv)

/-!
*Example 15.4.* Another note reads “Zero percent of our pots have cracks. We found zero cracked pots.” Can you find the total from that note alone?

*Proof.* A greenhouse with ten sound pots fits both clues. A greenhouse with fifty sound pots fits them too. The different totals give the same note. We need another clue.

*Lean.* noCracks.
-/

theorem noCracks :
    Rate 0 0 10 ∧ Rate 0 0 50 ∧ 10 ≠ 50 := by
  decide +kernel

/-!
*Figure 15. A row of five boxes.*

Trace the short bracket above the sunny shelf. Share the eighteen pots among those boxes. Now trace the long bracket and count all five boxes.

## Exercises

*Exercise 15.1.* Fourteen red flowers make up $`25\%` of a bunch. How many flowers are in the bunch?

*Hint.* How many quarters make a whole?

*Solution 15.1.* Four quarters make a whole. Put 14 in each quarter. Two quarters give 28 flowers. Double that for 56 flowers in the bunch.

*Lean.* redFlowers.
-/

theorem redFlowers :
    Rate 25 1 4 ∧ 2*14 = 28 ∧ 2*28 = 56 ∧
    Rate 25 14 56 := by
  decide +kernel

/-!
*Exercise 15.2.* A team filled 36 bags. That was $`150\%` of its goal. Was the goal bigger or smaller than 36? Find it.

*Hint.* A whole goal and half a goal make three equal halves.

*Solution 15.2.* The goal was smaller. Share 36 bags among three halves to get twelve in each half. Two halves give the goal of 24 bags.

*Lean.* bagGoal.
-/

theorem bagGoal :
    Rate 150 3 2 ∧ 3*12 = 36 ∧ 2*12 = 24 ∧
    24 < 36 ∧ Rate 150 36 24 := by
  decide +kernel

/-!
*Exercise 15.3.* A gardener uses $`70\%` of a roll of twine. Nine meters remain. How many meters were on the roll?

*Hint.* Does nine describe the part used or the part left?

*Solution 15.3.* The nine meters are the last $`30\%`. Three tenths give nine meters, so one tenth gives three meters. Ten tenths give 30 meters. The gardener used 21 meters.

*Lean.* leftoverTwine.
-/

theorem leftoverTwine :
    100-70 = 30 ∧ Rate 30 3 10 ∧
    3*3 = 9 ∧ 10*3 = 30 ∧
    Rate 30 9 30 ∧ Rate 70 21 30 ∧
    21+9 = 30 := by
  decide +kernel

/-!
*Exercise 15.4.* Two beds hold 80 plants altogether. Roses make up $`30\%` of the front bed and $`50\%` of the back bed. Both beds have the same number of roses. How many plants are in each bed?

*Hint.* Draw ten equal boxes for the front bed. Three boxes show its roses. How many boxes of that size would show the whole back bed?

*Solution 15.4.* The back bed has three boxes of roses too. That is half the back bed, so it has six boxes in all. The two beds fill sixteen boxes. Each has five plants. The front bed has 50 plants and the back bed has 30. Each has fifteen roses.

*Lean.* roseBeds.
-/

theorem roseBeds :
    2*3 = 6 ∧ 10+6 = 16 ∧ 16*5 = 80 ∧
    Rate 30 15 50 ∧ Rate 50 15 30 ∧
    ∀ a b r : Nat, a+b = 80 →
      Rate 30 r a → Rate 50 r b →
      a = 50 ∧ b = 30 ∧ r = 15 := by
  refine ⟨rfl,rfl,rfl,by decide,by decide,?_⟩
  intro a b r e f g
  unfold Rate at f g
  omega

end S6.Hundreds

/-!
# 16. A change in the garden
-/

namespace S6.Club

/-!
A row of bean plants is climbing a fence. Every Friday the garden club counts the plants that have reached the top. Last Friday there were twenty. Today there are 25. Mia writes “up five” on the board. Lee writes “up 25 percent.” Can both notes belong to the same row?

Write the count at the start on a card. Draw a box around it. When someone asks for the percent change, the count in that box is the whole you will use.

## What changed?

*Example 16.1.* Find the increase in the bean count, first in plants and then as a percent of the old count.

*Proof.* Count from twenty to 25. Five more plants reached the top. Lay out twenty counters in four groups of five. The extra five are as many as one of those groups.

One fourth of twenty is five. One fourth of a hundred is 25. The increase is 25 percent of the starting count. Both notes belong on the board.

*Lean.* fence.

*Example 16.2.* A second row goes from forty to 45 plants at the top. Which row has the greater percent increase?

*Proof.* This row also gains five. Make groups of five again. Forty takes eight groups. The increase is one eighth of the starting count.

An eighth of a hundred is twelve and a half. You can check by doubling twelve and a half to get 25, then taking four lots of 25. The second row gains 12.5 percent. The first row gains twice that percent.

*Lean.* secondRow.
-/

abbrev gain (start finish rate : Nat) : Prop :=
  0 < start ∧ start ≤ finish ∧
  100*(finish-start) = rate*start

abbrev dropBy (start finish rate : Nat) : Prop :=
  0 < start ∧ finish ≤ start ∧
  100*(start-finish) = rate*start

theorem fence :
    25-20 = 5 ∧ 4*5 = 20 ∧ 4*25 = 100 ∧
    gain 20 25 25 := by decide

theorem secondRow :
    45-40 = 5 ∧ 8*5 = 40 ∧
    1000*(45-40) = 125*40 ∧
    2*125 = 250 ∧ 4*250 = 1000 := by decide

/-!
## A smaller count

*Example 16.3.* A box holds 25 plant labels. After the club uses five, twenty remain. Is this a decrease of 25 percent?

*Proof.* Start with 25 labels this time. Cover the five used labels. Look at how many groups of five the box held at the start. It held five groups. One of those five groups is gone. That is a decrease of 20 percent.

The same change of five can give a different percent when you reverse the trip. Point to the number in the box on your card each time.

*Lean.* returnTrip.

*Theorem 16.4.* For an increase from a positive count, the starting count and the ending count fix the percent increase. Two different whole-number percents cannot both be right.

*Proof.* Take a hundred copies of the extra amount. That big pile is fixed. For a correct whole-number percent, you can make the pile by taking that many copies of the starting count.

Every new copy adds something because the starting count is positive. A larger number of copies would give a bigger pile. Only one number of copies can give the fixed pile.

*Lean.* fixedRate.
-/

theorem returnTrip :
    25-5 = 20 ∧ 5*5 = 25 ∧
    dropBy 25 20 20 ∧ ¬ dropBy 25 20 25 := by
  decide

theorem fixedRate (a b p q : Nat)
    (hp : gain a b p) (hq : gain a b q) :
    p = q :=
  Nat.eq_of_mul_eq_mul_right hp.1
    (hp.2.2.symm.trans hq.2.2)

/-!
*Figure 16. Two rows grow by five.*

Put a finger on each gold box in turn. How many green boxes belong to its starting row? Name the increase as a fraction of that row.

## Exercises

*Exercise 16.1.* A team fills thirty pots in the morning. By noon the count is 39. Find the percent increase.

*Hint.* How many pots make one tenth of the morning count?

*Solution 16.1.* The team added nine pots. Three pots make one tenth of thirty. Nine pots make three tenths, so the increase is 30 percent.

*Lean.* noon.

*Exercise 16.2.* A vine measures 0.80 meter one week and 1.00 meter the next. By what percent did its length increase?

*Hint.* Count in hundredths of a meter.

*Solution 16.2.* The length went from eighty hundredths to a hundred. It gained twenty hundredths. Twenty is a quarter of eighty. The length rose by 25 percent.

*Lean.* vine.

*Exercise 16.3.* A basket once held sixty bulbs. After planting, the count is down by 35 percent. How many are left?

*Hint.* First find 30 percent and 5 percent of sixty.

*Solution 16.3.* Thirty percent gives eighteen. Five percent gives three. The team planted 21 bulbs. Subtract 21 from sixty to leave 39.

*Lean.* bulbs.

*Exercise 16.4.* The number of flower heads has risen by 40 percent to 63. What was the first count? Explain why a second answer would fail.

*Hint.* Think of the old count as five equal groups. How many groups are in the new count?

*Solution 16.4.* Forty percent is two fifths. Five groups became seven. Each group must have nine heads because seven nines give 63. The original five groups had 45. Another group size could not give 63 in seven equal groups.

*Lean.* heads, firstCount.
-/

theorem noon :
    39-30 = 9 ∧ 3*10 = 30 ∧ 3*3 = 9 ∧
    gain 30 39 30 := by decide

theorem vine :
    100-80 = 20 ∧ 4*20 = 80 ∧
    gain 80 100 25 := by decide

theorem bulbs :
    30*60 = 100*18 ∧ 5*60 = 100*3 ∧
    18+3 = 21 ∧ dropBy 60 39 35 := by decide

theorem heads :
    40*5 = 2*100 ∧ 7*9 = 63 ∧ 5*9 = 45 ∧
    gain 45 63 40 := by decide

theorem firstCount (n : Nat) :
    gain n 63 40 ↔ n = 45 := by
  unfold gain
  omega

/-!
# 17. The seed stall

The garden club makes a pretend shop. A packet of sunflower seeds has a price tag of 3.60 credits. Each credit is worth a hundred little counters called cents. A sign over the packets says “Save 25 percent.”

Play the shopkeeper. Put a pile of counters beside the tag for the amount you will take off the price. Put the rest beside the packet. Which pile should the buyer hand you?

## Two ways to read the tag

*Example 17.1.* How much does the buyer save on the sunflower seeds? How much does the buyer pay?

*Proof.* Read the tag as 360 cents. A saving of 25 percent is one quarter. Divide 360 into four equal piles of ninety. Push one pile away. The three piles left make 270 cents. The buyer saves 0.90 credit and pays 2.70 credits.

*Lean.* sunflower.

*Theorem 17.2.* When the saving is an exact number of cents, you may take the saving away or find the percent still due. Both methods give the same price. Use a discount from zero through 100 percent.

*Proof.* Make a row of a hundred copies of the original price. Split the row at the discount number. A discount of 25 percent, for instance, puts 25 copies on one side and 75 on the other.

The first side equals a hundred copies of the saving. Remove this amount from the big row. What remains is a hundred copies of the amount due. It is also the remaining percent number of copies of the original price. That is exactly the check for the second method.

*Lean.* restOfPrice.
-/

theorem sunflower :
    4*90 = 360 ∧ 3*90 = 270 ∧
    dropBy 360 270 25 := by decide

theorem restOfPrice (n p saved : Nat)
    (rate : p ≤ 100) (exactCut : 100*saved = p*n) :
    100*(n-saved) = (100-p)*n ∧ saved ≤ n := by
  have small := Nat.mul_le_mul_right n rate
  constructor
  · rw [Nat.mul_sub, Nat.sub_mul, exactCut]
  · omega

/-!
## When the answer falls between cents

*Example 17.3.* A packet costs 2.35 credits. Take 10 percent off. The club rounds the saving to the nearest cent, with halfway amounts going up. What is the new price?

*Proof.* Ten percent of 235 cents is 23.5 cents. Halfway between 23 and 24, use 24. Now subtract. The buyer pays 211 cents, or 2.11 credits.

*Lean.* roundSaving.

*Example 17.4.* Another club rounds the amount due instead. Will the same packet have the same price there?

*Proof.* The new club wants 90 percent of 235 cents. That is 211.5 cents. Round up to 212 cents, or 2.12 credits.

The prices differ by one cent. Before rounding, 23.5 and 211.5 add back to 235. Rounding both halves up would make a total of 236. Ask which pile the shopkeeper rounds.

The same extra cent appears whenever both piles end in half a cent and together they make a whole number of cents. Remove the two half cents and keep them side by side. Together they made one cent. After rounding up, they account for two.

*Lean.* halfCents, roundDue.
-/

def nearCent (tenths : Nat) := (tenths+5)/10

theorem roundSaving :
    100*235 = 10*(10*235) ∧
    nearCent 235 = 24 ∧ 235-24 = 211 := by decide

theorem halfCents (s t : Nat) :
    nearCent (10*s+5) + nearCent (10*t+5) =
    nearCent ((10*s+5)+(10*t+5)) + 1 := by
  unfold nearCent
  omega

theorem roundDue :
    100*2115 = 90*(10*235) ∧
    nearCent 2115 = 212 ∧ 212-211 = 1 ∧
    235+2115 = 2350 ∧ 24+212 = 236 := by decide

/-!
*Figure 17. Two ways to round a price.*

Trace each path from the tag to the price at the bottom. Find the half cent in each path. What does rounding do to it?

## Exercises

*Exercise 17.1.* A bag of soil costs 4.50 credits. The discount is 20 percent. How many cents do you save and how many do you pay?

*Hint.* One fifth of a hundred is twenty.

*Solution 17.1.* A fifth of 450 cents is ninety cents. Take away ninety to get 360 cents. The saving and the amount paid add to 450.

*Lean.* soilBag.

*Exercise 17.2.* A tray costs 8.00 credits. Choose between 15 percent off and a coupon for 1.10 credits off. Which saves more?

*Hint.* Compare the two savings in cents.

*Solution 17.2.* Ten percent of 800 cents gives eighty. Five percent gives forty. Together that is 120 cents. The coupon saves 110 cents. Choose the percent discount to save ten more cents.

*Lean.* coupon.

*Exercise 17.3.* Round the saving, as the first club does. What happens to a 1.24 credit packet at 10 percent off?

*Hint.* Is the saving closer to twelve or thirteen cents?

*Solution 17.3.* The saving is 12.4 cents before rounding. Round down to twelve. The buyer pays 112 cents, or 1.12 credits.

*Lean.* smallPacket.

*Exercise 17.4.* A sign offers 25 percent off or one credit off. Find the starting price where those offers tie. Which is better above that price? Compare the exact savings before rounding.

*Hint.* Look for a price with a quarter worth a hundred cents.

*Solution 17.4.* Four lots of a hundred cents give 400 cents. The offers tie at 4.00 credits. Above 400 cents, a quarter of the price is more than a hundred cents. Then the percent offer saves more.

*Lean.* tiePrice.
-/

theorem soilBag :
    5*90 = 450 ∧ 90+360 = 450 ∧
    dropBy 450 360 20 := by decide

theorem coupon :
    10*800 = 100*80 ∧ 5*800 = 100*40 ∧
    80+40 = 120 ∧ 120-110 = 10 ∧
    15*800 = 100*120 := by decide

theorem smallPacket :
    100*124 = 10*(10*124) ∧
    nearCent 124 = 12 ∧ 124-12 = 112 := by
  decide

theorem tiePrice (cents : Nat) :
    (25*cents = 100*100 ↔ cents = 400) ∧
    (25*cents > 100*100 ↔ cents > 400) := by
  omega

/-!
# 18. Two taps on a tank

The garden model has a tank with two taps. A top tap lets water in. A bottom tap lets water out. The tank can hold twenty liters. Start with ten liters. For the questions on this page, pretend the taps measure exactly and no drops escape.

A sign by each tap says “20 percent.” The top tap adds 20 percent of what is in the tank. The bottom tap takes out 20 percent of what it finds. Make a guess. After you use the top tap and then the bottom one, will the water come back to the starting line?

## Stop after each tap

*Example 18.1.* Read the tank after each of the two changes.

*Proof.* The first whole is ten liters. One fifth of ten is two. Add two liters to reach twelve.

The second whole is twelve liters. Its fifth is 2.4 liters. Take 2.4 from twelve to leave 9.6 liters. The tank is 0.4 liter below the starting line. The second tap took a bigger drink because it found more water.

*Lean.* taps.

*Example 18.2.* What if the bottom tap goes first? Keep both signs at 20 percent.

*Proof.* Take two liters from ten. Now the top tap sees only eight liters. A fifth of eight is 1.6 liters. Adding that to eight brings the water to 9.6 liters. The middle readings were different, but the two final readings agree.

*Lean.* reverseTaps.
-/

theorem taps :
    gain 10000 12000 20 ∧ dropBy 12000 9600 20 ∧
    12000-9600 = 2400 ∧ 10000-9600 = 400 := by
  decide

theorem reverseTaps :
    dropBy 10000 8000 20 ∧ gain 8000 9600 20 ∧
    9600-8000 = 1600 ∧ 8000 ≠ 12000 := by decide

/-!
## A square of missing water

One liter is a thousand milliliters. Use milliliters to count the small differences. Begin with 10,000 milliliters again.

*Example 18.3.* Put 7 percent on both taps. How many milliliters will be missing after the top tap and then the bottom tap?

*Proof.* One percent of 10,000 is a hundred. The top tap adds seven hundreds. There are now 10,700 milliliters. One percent of this new amount is 107. The bottom tap removes seven lots of 107, or 749. It took 49 more than the first tap added. The tank holds 9,951 milliliters.

*Lean.* sevenTaps.

*Theorem 18.4.* Choose the same whole-number percent on both taps, from zero to a hundred. Start with ten liters and use the top tap first. To find the number of missing milliliters, multiply the number on the sign by itself.

*Proof.* Call the number on the sign $`p`. Each hundredth of the starting water is a hundred milliliters. The first tap adds $`p` lots of a hundred.

Share the added water across the hundred equal groups. Each group now holds $`100+p` milliliters. The bottom tap takes away $`p` new groups. Each group it takes contains $`p` extra milliliters. Altogether the extra amount removed is $`p\times p` milliliters.

Draw a square with $`p` rows of $`p` dots to see the loss. Each dot stands for one milliliter.

*Lean.* tankAmounts, squareLoss.
-/

def filled (p : Nat) := 100*(100+p)

def leftInTank (p q : Nat) := (100+p)*(100-q)

theorem sevenTaps :
    filled 7 = 10700 ∧ 7*107 = 749 ∧
    leftInTank 7 7 = 9951 ∧ 749-700 = 49 := by
  decide

theorem tankAmounts (p q : Nat)
    (hp : p ≤ 100) (hq : q ≤ 100) :
    gain 10000 (filled p) p ∧ filled p ≤ 20000 ∧
    dropBy (filled p) (leftInTank p q) q := by
  have bal : leftInTank p q + (100+p)*q =
      filled p := by
    unfold filled leftInTank
    rw [← Nat.mul_add, Nat.sub_add_cancel hq,
      Nat.mul_comm]
  unfold gain dropBy
  unfold filled at *
  have e : q*(100*(100+p)) = 100*((100+p)*q) := by
    ac_rfl
  rw [e]
  omega

theorem squareLoss (p : Nat) (hp : p ≤ 100) :
    leftInTank p p + p*p = 10000 := by
  unfold leftInTank
  rw [Nat.mul_sub, Nat.add_mul, Nat.add_mul,
    Nat.mul_comm p 100]
  have h := Nat.mul_le_mul_left p hp
  rw [Nat.mul_comm p 100] at h
  omega

/-!
*Theorem 18.5.* Choose two settings from zero to a hundred. To return to the starting line, the number of milliliters removed must equal a hundred times the top setting. For a fixed top setting, at most one whole-number bottom setting can work.

*Proof.* After the first tap there are a hundred groups, each holding a hundred milliliters plus the top setting. The bottom tap takes one of these new groups for each percent on its sign.

Count what the first tap added. It gave us a hundred times the top setting. Taking away exactly that amount leaves the original ten liters. Taking more or less misses the line. Since every group holds some water, two different numbers of groups cannot remove the same amount.

*Lean.* restoreLine, uniqueTap.
-/

theorem restoreLine (p q : Nat) (hq : q ≤ 100) :
    leftInTank p q = 10000 ↔
    (100+p)*q = 100*p := by
  have bal : leftInTank p q + (100+p)*q =
      (100+p)*100 := by
    unfold leftInTank
    rw [← Nat.mul_add, Nat.sub_add_cancel hq]
  omega

theorem uniqueTap (p a b : Nat)
    (ha : a ≤ 100) (hb : b ≤ 100)
    (u : leftInTank p a = 10000)
    (v : leftInTank p b = 10000) : a = b := by
  have ea := (restoreLine p a ha).mp u
  have eb := (restoreLine p b hb).mp v
  exact Nat.eq_of_mul_eq_mul_left
    (by omega : 0 < 100+p) (ea.trans eb.symm)

/-!
*Figure 18. Watch the starting line.*

Follow the dashed line from the first tank to the last. Point to the tank that supplies the whole for the second tap.

## Exercises

*Exercise 18.1.* Set both taps to 10 percent. Starting with ten liters, use the top tap and then the bottom tap. Give the final amount in liters.

*Hint.* Count the missing milliliters first.

*Solution 18.1.* Ten tens give a hundred milliliters. Subtract a hundred from 10,000 to get 9,900 milliliters. That is 9.9 liters.

*Lean.* tenTaps.

*Exercise 18.2.* Try the same steps with both taps at 50 percent. Is the loss half the original water?

*Hint.* Draw a square of fifty rows of fifty.

*Solution 18.2.* The loss is 2,500 milliliters. That is a quarter of 10,000. The tank holds 7.5 liters. Losing half would leave only five liters.

*Lean.* fiftyTaps.

*Exercise 18.3.* The top tap adds 25 percent to the ten liters. Which bottom setting returns the water to ten liters?

*Hint.* Find the amount to take from 12.5 liters.

*Solution 18.3.* Take out 2.5 liters. Five lots of 2.5 make 12.5. One fifth is 20 percent. Set the bottom tap to twenty.

*Lean.* backToTen.

*Exercise 18.4.* Both signs show the same whole number. After both taps the tank holds 9.375 liters. Find the setting. Can another setting work?

*Hint.* Find the missing milliliters and try squares near 25 times 25.

*Solution 18.4.* The loss is 625 milliliters. The square of 25 is 625. A smaller side would give fewer dots and a larger one would give more. Both signs must show 25 percent.

*Lean.* hiddenTap.
-/

theorem tenTaps :
    10*10 = 100 ∧ leftInTank 10 10 = 9900 := by
  decide

theorem fiftyTaps :
    leftInTank 50 50 = 7500 ∧ 50*50 = 2500 ∧
    4*2500 = 10000 ∧ 7500 ≠ 5000 := by decide

theorem backToTen (q : Nat) :
    filled 25 = 12500 ∧ 5*2500 = 12500 ∧
    (leftInTank 25 q = 10000 ↔ q = 20) := by
  unfold filled leftInTank
  omega

theorem hiddenTap (p : Nat) (hp : p ≤ 100) :
    leftInTank p p = 9375 ↔ p = 25 := by
  constructor
  · intro h
    have e := squareLoss p hp
    by_cases a : p < 25
    · have u : p ≤ 24 := by omega
      have b := Nat.mul_le_mul u u
      omega
    by_cases c : 25 < p
    · have v : 26 ≤ p := by omega
      have d := Nat.mul_le_mul v v
      omega
    omega
  · rintro rfl
    decide

/-!
# 19. Put the trays together

The club takes a photograph of two trays of seedlings. The first tray is small. The second is much larger. Under each photograph a label gives the percent of seeds that have sprouted. The club needs one label for the whole display.

Make a prediction. If one label says 80 percent and the other says 50 percent, must the new label be halfway between them? What else would you like to know about those trays?

## Points on a percent scale

*Example 19.1.* The small tray has ten seeds and eight sprouts. The large tray has ninety seeds and 45 sprouts. How far apart are the two marks on a percent scale?

*Proof.* Eight out of ten gives eighty out of a hundred. Forty-five out of ninety is half, or fifty out of a hundred. Put a mark at eighty and a mark at fifty. The distance is thirty steps. We say the rates differ by thirty percentage points.

*Lean.* pointGap.

*Example 19.2.* Another tray went from 50 percent sprouted to 80 percent sprouted. What was the increase in percentage points? What was the percent increase in the number of sprouts? There were a hundred seeds throughout.

*Proof.* The rates are thirty points apart, just as before. The counts went from fifty to eighty. Compare the extra thirty with the old fifty. Divide both by ten to get three fifths. The count rose by 60 percent. The old fifty is the whole for this last question.

*Lean.* pointsOrPercent.
-/

abbrev rateOf (sprouts seeds p : Nat) : Prop :=
  0 < seeds ∧ sprouts ≤ seeds ∧
    100*sprouts = p*seeds

theorem pointGap :
    rateOf 8 10 80 ∧ rateOf 45 90 50 ∧
    80-50 = 30 := by decide

theorem pointsOrPercent :
    rateOf 50 100 50 ∧ rateOf 80 100 80 ∧
    80-50 = 30 ∧ 30*5 = 3*50 ∧
    gain 50 80 60 := by decide

/-!
## One label for both

*Example 19.3.* What percent of all the seeds in the photograph have sprouted?

*Proof.* Count the seeds first. Ten and ninety give a hundred seeds. Count the sprouts. Eight and 45 give 53. The label should say 53 percent.

Halfway between fifty and eighty is 65. That misses the answer by twelve points. Most of the seeds are on the tray with the lower rate. Giving equal space to the two photographs would hide that fact.

*Lean.* trueLabel.

*Theorem 19.4.* If two trays each have the same positive number of seeds, their combined sprouting rate is halfway between their rates. Include the case where the two rates agree.

*Proof.* Draw two identical strips. Use one for each tray. Each strip has a hundred small spaces. Color as many spaces as the percent on its label.

Join the strips. Every small space stands for the same share of a tray because both trays hold the same number of seeds. Count all the colored spaces. The count is the sum of the two labels. The joined strip has two hundred spaces. To get the number per hundred, halve the color count. Half the sum is the halfway mark.

*Lean.* equalTrays.
-/

theorem trueLabel :
    10+90 = 100 ∧ 8+45 = 53 ∧ rateOf 53 100 53 ∧
    50+80 = 2*65 ∧ 65-53 = 12 := by decide

theorem equalTrays (a b n p q : Nat)
    (ha : rateOf a n p) (hb : rateOf b n q) :
    0 < n+n ∧ a+b ≤ n+n ∧
    200*(a+b) = (p+q)*(n+n) := by
  obtain ⟨hn, aa, ea⟩ := ha
  obtain ⟨_, bb, eb⟩ := hb
  refine ⟨by omega, by omega, ?_⟩
  rw [Nat.add_mul, Nat.mul_add p, Nat.mul_add q]
  omega

/-!
*Figure 19. Two trays on one card.*

The white dots mark sprouts. Count the dots in the top row. How much of the card belongs to the lower tray?

## Exercises

*Exercise 19.1.* A tray goes from 40 percent sprouted to 50 percent. It holds a hundred seeds. Give the change in points and the percent increase in sprouts.

*Hint.* Compare ten with forty.

*Solution 19.1.* The labels differ by ten points. Ten new sprouts are one fourth of forty. The count has risen by 25 percent.

*Lean.* tenPoints.

*Exercise 19.2.* Two trays hold fifty seeds each. Their labels say 30 percent and 90 percent. Find the combined rate by counting sprouts.

*Hint.* Each tray holds half a hundred seeds.

*Solution 19.2.* The first tray has fifteen sprouts and the second has 45. There are sixty sprouts among one hundred seeds. The rate is 60 percent, halfway between thirty and ninety.

*Lean.* twoFifties.

*Exercise 19.3.* Pool twenty seeds at 75 percent with eighty seeds at 25 percent. Which original label is nearer to the combined rate?

*Hint.* Do the larger tray first.

*Solution 19.3.* A quarter of eighty is twenty. Three quarters of twenty is fifteen. The combined 35 sprouts out of a hundred put us ten points above 25 and forty below 75. The lower label is nearer.

*Lean.* nearerTray.

*Exercise 19.4.* A tray with twenty seeds has fifteen sprouts. Add seeds that have not sprouted. How many must you add to make the rate exactly 60 percent?

*Hint.* The fifteen sprouts must be three fifths of the final number of seeds.

*Solution 19.4.* Split fifteen into three fives. Five groups of five give 25 seeds. Add five to the original twenty. The count is fixed because three equal groups of five are the only way to make fifteen in this calculation.

*Lean.* addDry.
-/

theorem tenPoints :
    50-40 = 10 ∧ 4*10 = 40 ∧ gain 40 50 25 := by
  decide

theorem twoFifties :
    rateOf 15 50 30 ∧ rateOf 45 50 90 ∧
    rateOf (15+45) (50+50) 60 ∧
    30+90 = 2*60 := by decide

theorem nearerTray :
    rateOf 15 20 75 ∧ rateOf 20 80 25 ∧
    rateOf (15+20) (20+80) 35 ∧
    35-25 = 10 ∧ 75-35 = 40 ∧ 10 < 40 := by
  decide

theorem addDry (k : Nat) :
    rateOf 15 (20+k) 60 ↔ k = 5 := by
  unfold rateOf
  omega

/-!
# 20. The missing garden record

It is the morning of the garden show. The club wants to hang a card above the display of seedlings. A splash of water has washed away the numbers on two labels. The gardeners mixed the plants yesterday. Nobody remembers how many seeds went into each tray.

Here is what the club can still read. Every seed went into either the sun tray or the shade tray. Eighty seeds went in. Exactly 66 sprouted. The sun tray had a 90 percent sprouting rate. The shade tray had a 70 percent rate. Neither rate was rounded.

## One display

*Example 20.1.* Write the combined rate as a fraction, a decimal and a percent.

*Proof.* Start with 66 out of eighty. Put both counts in pairs to get 33 out of forty. To use thousandths, multiply both numbers by 25. Forty lots of 25 give a thousand. Thirty-three lots of 25 give 825. The decimal is 0.825. Read this as 82.5 per hundred. The card should say 82.5 percent.

*Lean.* showCard.

*Example 20.2.* Could both trays have started with forty seeds?

*Proof.* Nine tenths of forty give 36 sprouts in the sun tray. Seven tenths give 28 in the shade tray. That would make 64 sprouts. It misses two. We need to look for a bigger sun tray.

*Lean.* trial.
-/

theorem showCard :
    66*40 = 33*80 ∧ 40*25 = 1000 ∧
    33*25 = 825 ∧ 66*1000 = 825*80 ∧
    66*100 = 82*80 + 40 ∧ 2*40 = 80 := by decide

theorem trial :
    rateOf 36 40 90 ∧ rateOf 28 40 70 ∧
    36+28 = 64 ∧ 66-64 = 2 := by decide

/-!
## Two labels

*Example 20.3.* Try moving a group of ten seeds on your drawing from shade to sun before counting the sprouts. Does that help?

*Proof.* Ten seeds at the shade rate would give seven sprouts. Ten at the sun rate would give nine. Changing one group adds two sprouts to the predicted count.

Draw fifty seeds in the sun tray and thirty in the shade tray. At nine sprouts per ten, fifty give 45. At seven per ten, thirty give 21. Together they give 66. The two new labels fit.

*Lean.* newLabels.

*Theorem 20.4.* Only the two labels we found can fit all four clues.

*Proof.* Imagine that every seed earned seven points. The eighty seeds would give 560 points. Now let each sun seed earn nine points instead. Every sun seed adds two extra points.

Why use points? In the sun tray, nine of every ten seeds sprouted. That gives ninety points for every nine sprouts. In the shade tray the count is seventy points for every seven sprouts. For either tray, multiplying its sprout count by ten gives all its points. The club needs 660 points in all.

The extra hundred points can only come from fifty sun seeds. That leaves thirty shade seeds. The rates then fix the sprout counts as well.

*Lean.* trayPoints, seedPlan.
-/

theorem newLabels :
    rateOf 7 10 70 ∧ rateOf 9 10 90 ∧ 9-7 = 2 ∧
    rateOf 45 50 90 ∧ rateOf 21 30 70 ∧
    50+30 = 80 ∧ 45+21 = 66 := by decide

theorem trayPoints (s t a b : Nat)
    (u : rateOf a s 90) (v : rateOf b t 70) :
    9*s = 10*a ∧ 7*t = 10*b ∧
    7*(s+t)+2*s = 10*(a+b) := by
  unfold rateOf at u v
  omega

theorem seedPlan (s t a b : Nat) :
    (s+t = 80 ∧ a+b = 66 ∧
     rateOf a s 90 ∧ rateOf b t 70) ↔
    (s = 50 ∧ t = 30 ∧ a = 45 ∧ b = 21) := by
  constructor
  · rintro ⟨_, _, u, v⟩
    have h := trayPoints s t a b u v
    omega
  · rintro ⟨rfl, rfl, rfl, rfl⟩
    decide

/-!
## When the labels are only estimates

*Example 20.5.* A visitor thought the two tray rates were rounded to the nearest ten percentage points. Could the counts still be recovered for sure under that rule?

*Proof.* Keep the total of eighty seeds and 66 sprouts. Try 48 seeds in sun with 44 sprouts and 32 seeds in shade with 22 sprouts.

Use a wide gate around each label. A rate from 85 percent up to but short of 95 percent rounds to ninety. For 48 seeds the lower edge is 40.8 sprouts and the upper edge is 45.6. The count of 44 fits inside.

The gate around seventy starts at 65 percent and ends just before 75 percent. For 32 seeds those edges are 20.8 and 24. A count of 22 fits there.

The first plan also fits both gates. Now there are at least two possible plans. That little note saying the rates were exact made a big difference.

*Lean.* gateEdges, twoPossiblePlans.
-/

abbrev fitsLabel (a n p : Nat) : Prop :=
  0 < n ∧ a ≤ n ∧
  (p-5)*n ≤ 100*a ∧ 100*a < (p+5)*n

theorem gateEdges :
    85*48 = 4080 ∧ 95*48 = 4560 ∧
    65*32 = 2080 ∧ 75*32 = 2400 := by decide

theorem twoPossiblePlans :
    48+32 = 80 ∧ 44+22 = 66 ∧
    fitsLabel 44 48 90 ∧ fitsLabel 22 32 70 ∧
    50+30 = 80 ∧ 45+21 = 66 ∧
    fitsLabel 45 50 90 ∧ fitsLabel 21 30 70 ∧
    48 ≠ 50 := by decide

/-!
*Figure 20. The labels are back.*

Read each row as a group of ten. Which marks stand for seeds that have not sprouted? Check the club’s card by counting those marks instead.

## Exercises

*Exercise 20.1.* How many seeds failed to sprout in each tray? What percent of the eighty seeds failed to sprout?

*Hint.* Start with the two restored labels.

*Solution 20.1.* Five seeds in sun and nine in shade failed to sprout. Together that is fourteen out of eighty. Take 82.5 percent away from a hundred percent to get 17.5 percent.

*Lean.* notSprouted.

*Exercise 20.2.* The club prints the combined sprouting rate to the nearest whole percent, rounding halfway up. Why could a visitor get the wrong count by using that label as an exact rate?

*Hint.* Try finding 83 percent of eighty.

*Solution 20.2.* The rate of 82.5 percent rounds to 83 percent. But 83 percent of eighty is 66.4. A visitor cannot count a fraction of a sprout. The label lost information.

*Lean.* roundedCard.

*Exercise 20.3.* Of the 45 sprouts from the sun tray, 60 percent have their first leaf. Of the 21 from the shade tray, one third have theirs. How many sprouts have a first leaf?

*Hint.* Which counts belong in the two starting boxes?

*Solution 20.3.* Use the sprouts. Three fifths of 45 give 27. A third of 21 gives seven. The total is 34.

*Lean.* leaves.

*Exercise 20.4.* Make a second display with eighty seeds. Keep the same exact tray rates. This time 62 seeds sprout. Find the four missing counts. Explain why they are forced.

*Hint.* Start with seven points for each of the eighty seeds again.

*Solution 20.4.* The club needs 620 points. Start at 560. Sixty more points mean thirty sun seeds. The remaining fifty go in shade. Nine tenths of thirty give 27 sprouts. Seven tenths of fifty give 35. That makes 62. No other sun count adds exactly sixty points.

*Lean.* nextShow.
-/

theorem notSprouted :
    50-45 = 5 ∧ 30-21 = 9 ∧ 5+9 = 14 ∧
    14*1000 = 175*80 ∧ 1000-825 = 175 := by
  decide

theorem roundedCard :
    (825+5)/10 = 83 ∧ 83*80 = 100*66+40 ∧
    ∀ k : Nat, 100*k ≠ 83*80 := by
  refine ⟨by decide, by decide, ?_⟩
  omega

theorem leaves :
    rateOf 27 45 60 ∧ 3*45 = 5*27 ∧
    3*7 = 21 ∧ 27+7 = 34 := by decide

theorem nextShow (s t a b : Nat) :
    (s+t = 80 ∧ a+b = 62 ∧
     rateOf a s 90 ∧ rateOf b t 70) ↔
    (s = 30 ∧ t = 50 ∧ a = 27 ∧ b = 35) := by
  unfold rateOf
  omega

end S6.Club

/-!
# Reading the Lean notebook

Pick a lesson you know well. Read one of its examples aloud and follow the notebook reference. First find the statement that ends just before the proof. Cover the proof while you give each number in the statement a unit.

Are we talking about a count, a length, a rate or a change in a rate? The same numeral can play several roles. The notebook uses a few different ways of representing those roles. This guide follows them in the order they appear.

## A ruler with finer marks

Nat denotes the whole numbers starting at zero. In the opening chapters the natural numbers count pieces of a chosen size. Look for tenths, hundredths and thousandths. Each function takes the digits in their printed order. Start with one of the worked labels and trace how many of the smallest marks each digit contributes.

Read roundingRule in Lesson 5. Find the hypothesis limiting the last digit. Then look for the halfway case. The garden club uses a particular rule at a tie. A different choice there would require a change to the statement. In hiddenReadings the question runs the other way. The sign is known and the possible measurements are the objects under study.

## Exact decimals in a calculation

In Lessons 6 through 10, Rat is the type of rational numbers. The expression with 1.8 and Rat in firstPour gives a decimal a precise numerical meaning. Lean checks the calculation using rational arithmetic. A printed zero at the end of a decimal can carry information about how a measurement was recorded even when it makes no change to the value in the equation.

Find matchedUnits. The letter called unit stands for the size of one piece. The proof uses the distributive law. Now read productPlaces. The exponents of ten count places in each factor. Identify what the sum of those exponents counts in the picture for Lesson 9.

In checkProduct and scaleDivision, find the hypotheses saying certain quantities are nonzero. A garden scoop has a positive size. The algebraic checks also work for some quantities that would be strange sizes for a scoop. The story tells us which values make sense here.

## A hundred copies

Rate in Lesson 11 takes three inputs. Read them in order as the percent, the amount being compared and the reference whole. The first condition insists on a positive whole. The next compares two products. To interpret it, imagine one pile with a hundred copies of the part and another with the indicated number of copies of the whole.

Lesson 12 uses Decimal to test a proposed group of digits and its place count. TenthsPercent uses one extra place for a percent that lies between two whole-number percents. Keep track of which number has been scaled before you read the equality.

For a useful contrast, compare Rate with rateOf in Lesson 19. The argument order has changed. Here rateOf describes sprouted seeds in a particular tray. It also checks that the sprout count cannot exceed the seed count. A comparison with a fundraising goal or a target number of pots need not have that restriction.

## A test you can run in reverse

In Lesson 18, tankAmounts concerns two independently chosen settings. Read the bound on each setting. It keeps the model within its capacity and prevents the bottom tap from being asked for more than all the water. In squareLoss both settings are the same. In hiddenTap the final amount is given. That last check rules out every other allowed setting.

The symbol $`\wedge` joins claims that must all be true. The symbol $`\leftrightarrow` asks for both directions of an implication. Try seedPlan near the end. Write down the meaning of its four letters before looking at the numbers on the right. From right to left, the result checks a proposed set of labels. From left to right, it says that any labels meeting the conditions have to be those very labels.

## What was checked

A proof using decide checks a statement by computation. Some proofs explicitly ask for computation in the kernel. Other proofs rearrange terms, invoke earlier results or use arithmetic tactics such as omega. Each proof has to establish the statement written above it. The separate proof map groups the supporting results with the example, rule or solution they serve.

The garden is a model. Marks are exact when a problem says they are exact. A measurement already rounded for a sign has lost some detail. A real sprouting rate is an observation about a group of seeds. The arithmetic alone cannot predict what the next group will do. Checking the units, the picture and the assumptions against a real garden remains work for the reader.

# Subject index

Entries give chapter and section in reading order. In the print edition, the links give page numbers.

adding decimals · 6.1, 6.2

adding water · 18.1

aligning decimal points · 6.1, 7.1

amount due · 17.1, 17.2

area · 9.1, 9.3

average of two percents · 19.2

base for a change · 16.1, 16.2

bean count · 16.1

box drawing · 15.1, 15.3

cents and credits · 17.1

checking a percent · 14.1

checking by adding · 7.1, 7.2, 7.4

checking by multiplication · 10.1, 10.2, 10.4

choosing the whole · 14.1, 14.2

columns, adding · 6.2

combined rate · 19.2, 20.1

combining two groups · 14.3

comparing decimals · 4.1, 4.2, 4.3

copying a group · 11.2, 11.3

counting tenths · 1.1, 1.2, 1.3

counting up · 7.3

coupon · 17.3

decimal divisors · 10.2

decimal places in products · 9.2

decimal places · 1.1, 2.1, 3.1, 3.2

decimal point · 1.1, 1.2

decimal without a last digit · 10.3

decrease · 16.2

difference · 7.1, 7.3

different names for one point · 4.2

different starting counts · 16.1

digit values · 1.2, 3.2

discount · 17.1, 17.2

display total · 20.1

dividing by a percent count · 15.2

dividing by ten · 8.2, 8.3

division · 10.1, 10.2, 10.4

equal prizes · 13.3

equal shares · 8.2, 10.1

equal steps · 4.1, 5.1

equal tray sizes · 19.2

equal units · 6.2, 7.1

exact measurements · 5.1, 5.3

exact rate · 20.2, 20.4

factors · 9.2

fence · 16.1

filling trays · 1.2, 1.3

finding the gap · 7.3, 7.4

finding the part · 13.1, 13.2

finding the percent · 14.1, 14.3

first different place · 4.2

four and five in rounding · 5.2

fraction names · 1.1, 2.1

fraction to percent · 11.2, 12.1, 12.3

garden show · 20.1

grid check · 9.1, 9.3

half a cent · 17.2

half a percent · 12.2, 14.3

halfway marks · 5.2, 5.3

hundred square · 11.1, 11.3, 13.1

hundredths · 2.1, 2.2, 2.3, 3.2

increase · 16.1, 16.3

inside zeros · 2.2, 3.3

leading zero · 2.2

length in centimeters · 3.1, 3.2, 3.3

length in millimeters · 3.1, 3.2, 3.3

less than sign · 4.1

loss after two changes · 18.2

matching parts of different wholes · 13.3, 15.3

meter stick · 3.1

milliliters · 18.2, 18.3

missing digits · 2.3, 3.3

missing labels · 20.2

missing whole · 15.1, 15.2

more than one hundred percent · 14.2, 15.3

multiplying before dividing · 13.2, 13.3

multiplying by ten · 8.1, 8.3

multiplying decimals · 9.1, 9.2, 9.3

nearest hundredth · 5.3

nearest tenth · 5.1, 5.2, 5.3

nearest whole meter · 5.1, 5.3

number line · 4.1, 4.2, 4.3

numbers between two marks · 4.3

old count · 16.3

one hundred percent · 11.1, 14.2

one percent · 13.2

one third · 10.3

ordering decimals · 4.1, 4.2, 4.3

peg on a string · 12.1, 12.3

per hundred · 11.1

percent change · 16.1, 19.1

percent left over · 15.3

percent sign · 11.1

percent to decimal · 12.1, 12.3

percent to fraction · 12.3, 15.1

percentage points · 19.1, 19.3

place chart · 8.1

possible readings · 5.3

powers of ten · 8.3

price tags · 17.1

quarters and halves · 13.1, 13.3, 15.3

quotient · 10.1, 10.2

rates, comparing · 19.1, 19.2

reading labels · 1.1, 2.1, 3.1

recovering labels · 20.3

regrouping · 6.2, 7.2

repeating decimal · 10.3

return to the starting line · 18.3

reversing a comparison · 14.2

rounded rate · 20.3

rounding a discount · 17.2, 17.3

rounding ties up · 5.2, 5.3

scaling both numbers · 10.2, 10.4

sprouts · 19.2, 20.2

square of a number · 18.2

subtracting decimals · 7.1, 7.2

successive changes · 18.1, 18.2

tank experiment · 18.1, 18.3

ten percent · 13.1, 13.3

tenths and hundredths · 12.2

tenths place · 1.1, 1.2, 2.1

thousandths · 3.1, 3.2, 3.3, 4.2

trading across zero · 7.2

trailing zeros · 2.2, 2.3, 3.3, 4.2

two different wholes · 16.2, 19.1

uncertainty in a sign · 20.3

undoing steps · 8.3, 8.4

unequal trays · 19.2

unknown side · 9.3

whole trays · 1.1, 1.2, 1.3

zero after the point · 12.2

zero as a placeholder · 8.2, 8.4

zero percent · 11.1, 15.2

zeros at the end · 6.1, 8.4

-/
