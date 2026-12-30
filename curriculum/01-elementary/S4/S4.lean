import Std

set_option doc.verso true
set_option doc.verso.suggestions false
set_option warningAsError true

/-!
# Big Numbers

A visit to the number museum

AItoBit Mathematics Series · Elementary · S4 · Working edition

# Preface

A museum is about to welcome visitor number one million. The keeper has a ribbon for that person. The newspaper has already printed the headline, but the keeper still has the ribbon. How could both be right?

By the end of this book you will have all the clues. Along the way there is a clock to read, a drawer of labels to sort and a whale to count, tile by tile.

## Before you go in

You will need a pencil, a sheet of paper and a few small objects you can move around. Beans or buttons work well. If you can add, subtract, multiply and divide small counts, come in.

Cut out ten small cards. Write a different digit on each, starting at zero and ending at nine. You can make spare cards when you want a digit twice. On another sheet, draw a long row of empty spaces. Try a digit in each of three spaces. Read the number you made, then switch two cards. How did its name change? What happened to the value of each card you moved?

Every time a number looks too big, ask what one thing in the picture stands for. It might be a single ticket, a whole bundle or a box of bundles. Point to the thing as you say its name.

## Four stops

In Chapters 1 to 5, trade small groups for bigger ones. Read a number one place at a time and then in groups of three digits. Pay special attention to the places with nothing in them.

In Chapters 6 to 10, decide which counts are greater and locate them on lines. Practice choosing a nearby round number. A rounded count can be useful even when you do not know the exact one. Start noticing when you would want the exact count back.

In Chapters 11 to 15, try the pencil methods on a second sheet. Write the column names at the top. When you carry a digit or open a bundle, tell your partner what unit you moved.

In Chapters 16 to 20, take a job at the Museum of Big Numbers. Think about the units in your answer. Does the person at the printer need a count of labels or a count of printed digits? Does the keeper at the door want all the visitors so far or just the number needed to reach a million?

## A note for a reading partner

Every lesson has four challenges. Start with a drawing or a guess before moving on to a hint. In the print edition, look beyond the set of exercises for the worked solutions. The offline web edition lets you open a hint and a solution separately.

Invite the child to challenge the story. Which quantities were measured? Which ones did we choose for our model? What would change if the printer used leading zeros, if the clock stopped at night or if some visitors entered through a different door?

The short notebook references lead to a collection of formal checks after the lessons. That section is for a curious adult or older reader. You can use all the pictures and solve all the puzzles without opening it.
-/

/-!
# 1. Build a hundred
-/

namespace S4.Places

/-!
Make a counting kit out of squared paper. You will need some loose squares, some long strips and a big square mat. Use the same size of little square for every piece of your kit.

A loose square stands for one. A strip has ten little squares in a row. We call it a ten. A mat has ten rows with ten little squares in each row. You can lay strips across the mat to check the fit. If you prefer to draw the kit, use a different color for each kind of piece. Run a finger along one strip. Now run it down the edge of the mat.

## Ten strips make a mat

*Example 1.1.* How many little squares cover the mat? Count them without touching every square.

*Proof.* Put one strip across the top row. Put another across the row below it. Keep going until every row has a strip.

Count by tens as you go. Ten, twenty, thirty, forty, fifty, sixty, seventy, eighty, ninety, one hundred. You used ten strips of ten squares. Write $`10\times10=100`. A full mat stands for one hundred.

*Lean.* stripCounts, fullMat.
-/

def tens : Nat → List Nat
  | 0 => []
  | n+1 => tens n ++ [(n+1)*10]

theorem stripCounts :
    tens 10 =
    [10,20,30,40,50,60,70,80,90,100] := by decide

theorem fullMat :
    (tens 10).length = 10 ∧ 10*10 = 100 := by decide

/-!
*Example 1.2.* Eli has nine strips and nine loose squares. His friend gives him one more loose square. Can he cover a mat now?

*Proof.* Nine strips cover ninety little squares. The loose squares bring the count to ninety-nine. The gift makes ten loose squares. Lay them along the last row. They fill it from end to end. Eli can cover the whole mat. That shows $`99+1=100`.

*Lean.* lastSquare.
-/

theorem lastSquare :
    9*10 = 90 ∧ 90+9 = 99 ∧ 9+1 = 10 ∧
    9*10+10 = 100 ∧ 99+1 = 100 := by decide

/-!
## Play the trading game

Pick a partner to run the trade desk. At the desk you can trade ten loose squares for one strip. You can also trade ten strips for one mat. To make a trade, hand over the old pieces before you take the new piece.

*Theorem 1.3.* Either trade keeps the number of little squares the same, even if you have other pieces on the table.

*Proof.* For the first trade, put the ten loose squares in a row. Each has a matching place on the new strip. You give up ten and get ten back. For the second trade, line up the ten strips. Each has a matching row on the mat. You give up a hundred and get a hundred back.

Leave every other piece alone. Its count stays the same too. So the whole count stays the same. You can undo either trade by matching the pieces in the other direction.

*Lean.* tradeOnes, tradeTens.
-/

def kit (mats strips loose : Nat) :=
  mats*100 + strips*10 + loose

theorem tradeOnes (m t u : Nat) :
    kit m t (u+10) = kit m (t+1) u := by
  unfold kit
  omega

theorem tradeTens (m t u : Nat) :
    kit m (t+10) u = kit (m+1) t u := by
  unfold kit
  omega

/-!
*Example 1.4.* Jo takes twelve strips and four loose squares to the desk. What can she carry back after trading ten strips?

*Proof.* Slide ten strips into a pile. Two stay behind. Trade the pile for one mat. Jo now has one mat, two strips and four loose squares. The mat gives a hundred, the strips give twenty and the loose squares give four. That is 124 little squares.

*Lean.* joTrades.
-/

theorem joTrades :
    12 = 10+2 ∧ 2*10 = 20 ∧
    kit 0 12 4 = 124 ∧ kit 1 2 4 = 124 := by decide

/-!
*Figure 1. Ten strips and a hundred mat.*

Match each strip to a row of the mat. Point to the row that finishes the hundred.

## Exercises

*Exercise 1.1.* Cover six rows of a mat with strips. How many squares have you covered? How many more strips do you need?

*Hint.* Look at the rows still showing.

*Solution 1.1.* Six groups of ten give sixty squares. Four rows are still showing. Four more strips fill them. Check with $`60+40=100`.

*Lean.* bareRows.
-/

theorem bareRows :
    6*10 = 60 ∧ 6+4 = 10 ∧ 4*10 = 40 ∧
    60+40 = 100 := by decide

/-!
*Exercise 1.2.* A tray holds eight strips and twenty loose squares. Show how to trade everything for one mat.

*Hint.* Look for groups of ten among the loose squares first.

*Solution 1.2.* Make two groups of ten loose squares. Trade them for two strips. With the eight strips already on the tray, you have ten. Trade those for one mat.

*Lean.* trayTrades.
-/

theorem trayTrades :
    2*10 = 20 ∧ 8+2 = 10 ∧
    kit 0 8 20 = kit 0 10 0 ∧
    kit 0 10 0 = kit 1 0 0 := by decide

/-!
*Exercise 1.3.* Lin trades ten strips for a mat but forgets to hand over the strips. How many little squares does her table show now? How many extra did she count?

*Hint.* Count the strips and the mat separately.

*Solution 1.3.* The strips show 100 and the mat shows 100. The table shows 200. That is 100 too many. Lin needs to give the strips back.

*Lean.* extraMat.
-/

theorem extraMat :
    kit 0 10 0 = 100 ∧ kit 1 10 0 = 200 ∧
    100+100 = 200 := by decide

/-!
*Exercise 1.4.* I covered a mat with strips and loose squares. I used exactly nineteen pieces. A strip counts as one piece. Can you find how many strips I used? Try to explain why there is only one answer.

*Hint.* Start with ten strips. Take away one strip and fill its row with loose squares. Count the pieces again.

*Solution 1.4.* Nine strips and ten loose squares give nineteen pieces. They cover exactly 100 squares. Ten strips would give only ten pieces. More than ten strips would not fit. With eight strips or fewer, at least two rows need loose squares. That takes at least twenty loose squares alone. Only nine strips can work.

*Lean.* nineteenPieces, stripPuzzle.
-/

theorem nineteenPieces :
    9+10 = 19 ∧ kit 0 9 10 = 100 := by decide

theorem stripPuzzle (t u : Nat)
    (full : kit 0 t u = 100) :
    t ≤ 10 ∧ (t = 10 → t+u = 10) ∧
    (t ≤ 8 → 20 ≤ u) ∧
    (t+u = 19 ↔ t = 9 ∧ u = 10) := by
  unfold kit at full
  omega


/-!
# 2. A place for each digit

Fold a sheet of paper into three tall columns. Open it and write “Hundreds” above the left column, “Tens” above the middle and “Ones” above the right. You have made a place value chart.

A digit is one of the marks we use to write numbers. Our digits are 0, 1, 2, 3, 4, 5, 6, 7, 8 and 9. A digit's place tells us what to count. When you use the paper kit, count mats in the hundreds place, strips in the tens place and loose squares in the ones place.

## An empty column has a job

*Example 2.1.* I have four mats, no strips and six loose squares. What number should I write? Say its name too.

*Proof.* Write 4 in the hundreds column. The tens column has no strips, so write 0 there. Write 6 in the ones column. Read the three digits together as 406, four hundred six.

The 4 stands for 400. The 0 stands for no tens. The 6 stands for six ones. You can show the parts with $`400+0+6=406`. This way of writing a number as a sum of the values of its digits is called expanded form.

*Lean.* emptyMiddle.
-/

def small (n : Nat) :=
  ["zero","one","two","three","four","five","six",
   "seven","eight","nine","ten","eleven","twelve",
   "thirteen","fourteen","fifteen","sixteen",
   "seventeen","eighteen","nineteen"].getD n ""

def shortName (n : Nat) :=
  if n < 20 then small n else
  ["","","twenty","thirty","forty","fifty","sixty",
   "seventy","eighty","ninety"].getD (n/10) "" ++
    (if n%10 = 0 then "" else "-" ++ small (n%10))

def groupName (n : Nat) :=
  if n < 100 then shortName n else
  small (n/100) ++ " hundred" ++
    (if n%100 = 0 then ""
     else " " ++ shortName (n%100))

theorem emptyMiddle :
    4*100 = 400 ∧ 0*10 = 0 ∧
    kit 4 0 6 = 406 ∧
    400+0+6 = 406 ∧
    groupName 406 = "four hundred six" := by decide

/-!
*Example 2.2.* A friend writes 46 on a label for the same kit. What happened to the four? What would 460 mean?

*Proof.* Start at the right edge of 46. The 6 is in the ones place. The 4 is next to it in the tens place. That makes $`40+6=46`. The label calls for four strips where we wanted four mats.

For 460, start at the right again. There are zero ones, six tens and four hundreds. The value is $`400+60+0=460`. You can leave the zero part out of the sum and write $`400+60`. Keep the zero when you write the digits together.

*Lean.* labelCheck.
-/

theorem labelCheck :
    kit 0 4 6 = 46 ∧ 4*10 = 40 ∧
    40+6 = 46 ∧ 46 ≠ 406 ∧
    kit 4 6 0 = 460 ∧ 6*10 = 60 ∧
    400+60+0 = 460 ∧ 400+60 = 460 := by decide

/-!
## Read the parts back

*Theorem 2.3.* With one digit in each column, you can find all three digits again from the total. Make as many hundreds as you can. Make tens from what is left. The last loose squares tell the ones.

*Proof.* In a filled chart there can be at most nine strips and nine loose squares beside the mats. Even nine strips and nine loose squares give only 99. That is too little for another hundred. So the full hundreds you can make are exactly the mats.

Put the mats aside. You can count the strips next. The loose squares cannot make another strip because there are at most nine of them. That leaves exactly the ones in the last place. So the three counts you get back are the three digits you wrote.

*Lean.* belowHundred, readChart.
-/

theorem belowHundred (t u : Nat)
    (a : t < 10) (b : u < 10) :
    10*t + u ≤ 99 ∧ 9*10 + 9 = 99 := by
  omega

theorem readChart (h t u : Nat)
    (a : t < 10) (b : u < 10) :
    kit h t u / 100 = h ∧
    kit h t u % 100 = t*10 + u ∧
    kit h t u % 100 / 10 = t ∧
    kit h t u % 10 = u := by
  unfold kit
  omega

/-!
*Example 2.4.* Read 333. If all three digits look alike, do they have the same value?

*Proof.* The first 3 counts three mats. The middle 3 counts three strips. The last 3 counts three loose squares. Their values are 300, 30 and 3. Add $`300+30+3` to get 333. The name is three hundred thirty-three.

*Lean.* threeThrees.
-/

theorem threeThrees :
    3*100 = 300 ∧ 3*10 = 30 ∧
    300 ≠ 30 ∧ 30 ≠ 3 ∧ 300 ≠ 3 ∧
    300+30+3 = 333 ∧ kit 3 3 3 = 333 ∧
    groupName 333 = "three hundred thirty-three" :=
  by decide

/-!
*Figure 2. Four mats and six loose squares.*

Read the chart from left to right. Which digit keeps a place for the missing strips?

## Exercises

*Exercise 2.1.* Put 582 on your chart. Tell a partner what to draw without saying “five hundred eighty-two.” Use only mats, strips and loose squares.

*Hint.* Point to one digit at a time.

*Solution 2.1.* Ask for five mats, eight strips and two loose squares. Your partner can check by adding the three parts. The expanded form is $`500+80+2=582`.

*Lean.* drawingOrder.
-/

theorem drawingOrder :
    kit 5 8 2 = 582 ∧ 5*100 = 500 ∧
    8*10 = 80 ∧ 500+80+2 = 582 := by decide

/-!
*Exercise 2.2.* Make two labels. One is for seven hundred nine. The other is for seven hundred ninety. Which place needs a zero on each label?

*Hint.* Ask whether you need nine strips or nine loose squares.

*Solution 2.2.* Seven hundred nine needs nine ones and no tens. Write 709. Seven hundred ninety needs nine tens and no ones. Write 790. Check by reading $`700+9` and $`700+90`.

*Lean.* nineMoves.
-/

theorem nineMoves :
    kit 7 0 9 = 709 ∧ kit 7 9 0 = 790 ∧
    700+9 = 709 ∧ 700+90 = 790 := by decide

/-!
*Exercise 2.3.* Noah has two mats, thirteen strips and one loose square. He wants to put 13 into the tens column. How can he make room for a single digit there?

*Hint.* Visit the trade desk before filling in the chart.

*Solution 2.3.* Trade ten strips for a mat. Three strips stay. Noah now has three mats, three strips and one loose square. The chart reads 331.

*Lean.* noahTrades.
-/

theorem noahTrades :
    10+3 = 13 ∧ 2+1 = 3 ∧
    kit 2 13 1 = kit 3 3 1 ∧
    kit 3 3 1 = 331 := by decide

/-!
*Exercise 2.4.* My three-digit number has no tens. Its digits add to eleven. The hundreds digit is three more than the ones digit. What is my number?

*Hint.* Draw a dot for each of the eleven counts. Put three dots in the hundreds column. Share the rest equally between hundreds and ones.

*Solution 2.4.* Three dots set aside leave eight. Split eight into four and four. The hundreds column gets its three extra dots, so it has seven. The ones column has four. Put a zero in the middle. The number is 704. Check that seven and four make eleven and that four plus three makes seven.

*Lean.* secretChart.
-/

theorem secretChart (h t u : Nat)
    (empty : t = 0) (sum : h+t+u = 11)
    (extra : h = u+3) :
    h = 7 ∧ u = 4 ∧ kit h t u = 704 ∧
    3+8 = 11 ∧ 4+4 = 8 ∧ 4+3 = 7 := by
  unfold kit
  omega


/-!
# 3. The next square after 999

Imagine a wall hanging for the school hall. Each child draws a tiny picture on a paper square. You help count the pictures before the class puts them up. There are too many to spread across your desk.

Use a small card for each ten pictures and a bigger card for each hundred. Think back to the trade desk. What could you do when the cards marked 100 start to pile up?

## A new packet

*Example 3.1.* Put ten cards marked 100 in an envelope. How many pictures does it stand for?

*Proof.* Count the hundreds as you slide them in. Say 100, 200, 300, 400, 500, 600, 700, 800, 900, then one thousand. Ten groups of a hundred give $`10\times100=1{,}000`.

Label the envelope 1,000. The 1 tells you there is one thousand. The three zeros show that there are no extra hundreds, tens or ones outside the envelope.

*Lean.* countHundreds.
-/

def stack (k h t u : Nat) :=
  k*1000 + kit h t u

theorem countHundreds :
    (List.range 10).map (fun i => (i+1)*100) =
    [100,200,300,400,500,600,700,800,900,1000] ∧
    10*100 = 1000 ∧ stack 1 0 0 0 = 1000 := by
  decide

/-!
## Three trades for one new picture

*Example 3.2.* The class has 999 pictures. One more arrives. What happens on the chart?

*Proof.* Before the new picture arrives, there are nine hundreds, nine tens and nine ones. Put the new square with the nine ones. That makes ten ones. Trade them for a ten. The ones column is empty.

Now there are ten tens. Trade those for a hundred. The tens column is empty too. You have ten hundreds. Trade them for a thousand. You need a new place to the left of hundreds. Write 1 there and 0 in each of the other three places.

Read $`999+1=1{,}000`. Only one picture arrived, even though every digit changed.

*Lean.* nextPicture.
-/

theorem nextPicture :
    kit 9 9 9 = 999 ∧ 9+1 = 10 ∧
    999+1 = kit 9 9 10 ∧
    kit 9 9 10 = kit 9 10 0 ∧
    kit 9 10 0 = kit 10 0 0 ∧
    kit 10 0 0 = stack 1 0 0 0 ∧
    999+1 = 1000 := by decide

/-!
*Theorem 3.3.* If the last three places are all nines, one more makes another full thousand and leaves zeros in those three places.

*Proof.* Leave the full envelopes alone. The last three digits count what is outside the envelopes. Nine hundreds, nine tens and nine ones give 999, just as before. With one more you can make all three trades in Example 3.2. You get one new envelope with nothing left outside. Put it beside the envelopes you already had. Your count of thousands goes up by one.

*Lean.* fullPacket, nextPacket.
-/

theorem fullPacket (k h t u : Nat) :
    stack k (h+10) t u = stack (k+1) h t u := by
  unfold stack kit
  omega

theorem nextPacket (k : Nat) :
    stack k 9 9 9 + 1 = stack (k+1) 0 0 0 := by
  unfold stack kit
  omega

/-!
## A little past a thousand

*Example 3.4.* The next class brings 23 pictures after the first thousand. What goes in each place?

*Proof.* Keep the full envelope. The new pictures make two tens and three ones. There is no loose hundred. Read the four places as one thousand, zero hundreds, two tens and three ones. Write $`1{,}000+20+3=1{,}023`. Say “one thousand twenty-three.”

*Lean.* nextClass.
-/

def readName (n : Nat) :=
  if n = 1000000 then "one million" else
  if n < 1000 then groupName n else
  groupName (n/1000) ++ " thousand" ++
    (if n%1000 = 0 then ""
     else " " ++ groupName (n%1000))

theorem nextClass :
    2*10+3 = 23 ∧ stack 1 0 2 3 = 1023 ∧
    1000+20+3 = 1023 ∧
    readName 1023 = "one thousand twenty-three" :=
  by decide

/-!
Play the picture game with a partner. Start with a chart showing 999. One partner pretends to bring a new picture through the door. The other partner makes the trades. Each time a column empties, point to its place and say what must be written there. Switch jobs and start with some full envelopes already on the table.

*Figure 3. One more picture.*

Follow the trades from ones to thousands. Where should you write a zero after each trade?

## Exercises

*Exercise 3.1.* There are nine cards marked 100 inside an open envelope. How many pictures are missing from a full thousand? Give the answer in hundreds and then in tens.

*Hint.* Count the empty space for one more card marked 100.

*Solution 3.1.* Nine hundreds make 900. One more hundred fills the envelope. That is ten tens. Check with $`900+100=1{,}000`.

*Lean.* fillEnvelope.
-/

theorem fillEnvelope :
    9*100 = 900 ∧ 900+100 = 1000 ∧
    10*10 = 100 := by decide

/-!
*Exercise 3.2.* Read the picture count just after 2,999. Explain why it does not take a whole new set of a thousand pictures to get there.

*Hint.* Leave the two full envelopes closed.

*Solution 3.2.* The 999 outside are one short of filling the next envelope. One picture finishes it. That makes three full envelopes, so $`2{,}999+1=3{,}000`.

*Lean.* thirdEnvelope.
-/

theorem thirdEnvelope :
    stack 2 9 9 9 = 2999 ∧
    stack 3 0 0 0 = 3000 ∧ 2999+1 = 3000 := by
  decide

/-!
*Exercise 3.3.* A label reads 4,008. Bea says it means four full envelopes and eight cards marked 10. What would her label need to say?

*Hint.* Touch the digit just to the left of the ones.

*Solution 3.3.* In 4,008 the tens place has zero. The eight counts ones. Eight cards marked 10 would stand for eighty pictures. Bea needs the label 4,080.

*Lean.* beasLabel.
-/

theorem beasLabel :
    stack 4 0 0 8 = 4008 ∧ 8*10 = 80 ∧
    stack 4 0 8 0 = 4080 ∧ 4008 ≠ 4080 := by
  decide

/-!
*Exercise 3.4.* A full envelope held ten cards marked 100. A helper took out some cards and traded each one for ten cards marked 10. There are now 37 cards altogether, counting the ones still in the envelope. How many of the original cards came out?

*Hint.* For one trade you lose one card and get ten back. Start with ten cards. Follow the count after each trade.

*Solution 3.4.* Each trade adds nine cards to the count. Count on from ten to nineteen, then to twenty-eight, then to thirty-seven. That takes three trades. Seven of the original cards remain. The three traded cards give thirty cards marked 10. Check with $`7+30=37`. The picture count is still 1,000.

*Lean.* cardTrail, cardPuzzle.
-/

theorem cardTrail :
    1+9 = 10 ∧ 10+9 = 19 ∧ 19+9 = 28 ∧
    28+9 = 37 ∧ 7+30 = 37 := by decide

theorem cardPuzzle (kept traded : Nat)
    (start : kept+traded = 10)
    (finish : kept+traded*10 = 37) :
    kept = 7 ∧ traded = 3 ∧ traded*10 = 30 ∧
    kit kept (traded*10) 0 = 1000 := by
  unfold kit
  omega


/-!
# 4. Read a big number in little groups

Write some digits on small cards. Set them down in a long row. Imagine an announcer trying to read a large crowd count on a busy scoreboard. Where could the announcer pause?

Start at the right edge of the number. Count three digits and put a comma just before that group. For a number with five or six digits, call the part before the comma the thousands group. Call the three digits after the comma the last group.

## Give the first group a name

*Example 4.1.* The scoreboard shows 302,045. How would you read that count aloud?

*Proof.* Cover the last three digits. The first group says 302. Read it as “three hundred two” and add the word “thousand.”

Move your hand and read the last group, 045. It has no hundreds, four tens and five ones. That makes forty-five. Put the parts together and say “three hundred two thousand forty-five.” The two parts are $`302{,}000+45=302{,}045`.

*Lean.* crowdCount.
-/

def blocks (left right : Nat) :=
  left*1000 + right

theorem crowdCount :
    blocks 302 45 = 302045 ∧ kit 0 4 5 = 45 ∧
    readName 302045 =
      "three hundred two thousand forty-five" := by
  decide

/-!
*Example 4.2.* Put the cards 2, 4, 3, 0 and 5 in that order. Where should the comma go? How much is the first 2 worth?

*Proof.* From the right, touch 5, then 0, then 3. Put the comma before that 3. You have 24,305. The first group means twenty-four thousands. It has two tens of thousands and four more thousands. The first 2 is worth 20,000.

The last group is 305. Read the whole number as “twenty-four thousand three hundred five.”

*Lean.* firstTwo.
-/

theorem firstTwo :
    blocks 24 305 = 24305 ∧
    2*10000 = 20000 ∧ 20000+4000 = 24000 ∧
    readName 24305 =
      "twenty-four thousand three hundred five" := by
  decide

/-!
## Save three places

*Theorem 4.3.* When you write a five-digit or six-digit number in thousands and extras, with fewer than a thousand extras, the group before the comma tells you how many full thousands you have. Keep exactly three places for the extras, even when some places need zeros.

*Proof.* Think of a full envelope for each thousand. Set those envelopes aside. The loose part can have hundreds, tens and ones. Even nine of each give only 999. None of the extras can fill another whole envelope.

If you break open a full envelope, you have at least a thousand outside. That would be too much for the three places. So there is just one way to count the full envelopes while leaving fewer than a thousand outside. Use the hundreds, tens and ones of what is left for the last three places.

*Lean.* unpackBlocks, oneGrouping.
-/

theorem unpackBlocks (a b : Nat) (h : b < 1000) :
    blocks a b / 1000 = a ∧
    blocks a b % 1000 = b := by
  unfold blocks
  omega

theorem oneGrouping (a b c d : Nat)
    (h : b < 1000) (k : d < 1000)
    (e : blocks a b = blocks c d) :
    a = c ∧ b = d := by
  unfold blocks at e
  omega

/-!
*Example 4.4.* Write “eighty thousand sixteen.” Why is there a zero just after the comma?

*Proof.* Write 80 for the thousands. Sixteen has one ten and six ones, with no hundreds. Its three places read 016. Join the groups to get 80,016. The zero holds the hundreds place. Check by reading $`80{,}000+16=80{,}016`.

*Lean.* sixteenMore.
-/

theorem sixteenMore :
    kit 0 1 6 = 16 ∧ blocks 80 16 = 80016 ∧
    readName 80016 = "eighty thousand sixteen" := by
  decide

/-!
*Figure 4. Two groups on a scoreboard.*

Read the green group and say “thousand.” Point to the hundreds place in the blue group. What is there?

## Exercises

*Exercise 4.1.* The announcer says “fifty-two thousand seven.” Max writes 52,700. Fix his record and read back the number he wrote.

*Hint.* Which of the three places after the comma should hold the seven?

*Solution 4.1.* Seven is in the ones place. Fill the other two places with zeros. Run your finger back from the end of the number. Check that the seven is the first digit your finger meets. Write 52,007. Max put seven in the hundreds place. His record says “fifty-two thousand seven hundred.”

*Lean.* sevenOnes.
-/

theorem sevenOnes :
    blocks 52 7 = 52007 ∧
    readName 52007 = "fifty-two thousand seven" ∧
    readName 52700 =
      "fifty-two thousand seven hundred" := by decide

/-!
*Exercise 4.2.* What should you say when you reach the comma in 610,000? How many hundred thousands does the first digit stand for?

*Hint.* Cover the three zeros. Read the part you can see, then name its group.

*Solution 4.2.* Say “six hundred ten thousand.” The first digit stands for six hundred thousands, worth 600,000. One ten thousand brings the total to 610,000. There are no extras to say after “thousand.”

*Lean.* quietZeros.
-/

theorem quietZeros :
    6*100000 = 600000 ∧ 600000+10000 = 610000 ∧
    readName 610000 = "six hundred ten thousand" :=
  by decide

/-!
*Exercise 4.3.* Write $`40{,}000+900+8` as one number. Trade papers and have a partner read your answer aloud.

*Hint.* Which place between 900 and 8 has no part in the sum?

*Solution 4.3.* There are forty thousands. The extras are nine hundreds, no tens and eight ones. The last group is 908. Write 40,908 and say “forty thousand nine hundred eight.”

*Lean.* scoreParts.
-/

theorem scoreParts :
    kit 9 0 8 = 908 ∧ 40000+900+8 = 40908 ∧
    readName 40908 =
      "forty thousand nine hundred eight" := by
  decide

/-!
*Exercise 4.4.* A six-digit number has the same three digits before and after the comma, in the same order. The middle digit of each group is zero. Each group has twice as many hundreds as ones. The digits in one group add to nine. What number belongs on the scoreboard?

*Hint.* Draw three equal piles of dots to share the nine. Use two piles for the hundreds and one for the ones.

*Solution 4.4.* Nine splits into three threes. Two piles give six for the hundreds. One pile gives three for the ones. The group is 603. Write it twice to get 603,603. Read “six hundred three thousand six hundred three.”

*Lean.* matchingGroups.
-/

theorem matchingGroups (h u : Nat)
    (sum : h+u = 9) (twice : h = u+u) :
    h = 6 ∧ u = 3 ∧
    blocks (kit h 0 u) (kit h 0 u) = 603603 ∧
    readName 603603 =
      "six hundred three thousand six hundred three"
    := by
  refine ⟨by omega, by omega, ?_, by decide⟩
  unfold blocks kit
  omega


/-!
# 5. A place for a million

Make a strip of paper long enough for seven digit cards. Leave a little space for a comma after every three places, starting at the right. Point to the places as you name them. Ones, tens, hundreds, thousands, ten thousands, hundred thousands. What could we call the next place?

## Ten of the biggest bundles

*Example 5.1.* Each truck in a long line carries 100,000 beads. How many beads do ten trucks carry?

*Proof.* Count the loads together. Two trucks carry 200,000. Five trucks carry 500,000. Another five carry another 500,000. Add the two halves. The total is $`1{,}000{,}000`. Say “one million.”

Put a 1 in the new place at the left of your strip. Put a zero in each of the other six places. There are no extra thousands and no extra ones to say after “million.” Ten hundred thousands make one million.

*Lean.* truckLoads.
-/

theorem truckLoads :
    2*100000 = 200000 ∧ 5*100000 = 500000 ∧
    500000+500000 = 1000000 ∧
    10*100000 = 1000000 ∧
    readName 1000000 = "one million" := by decide

/-!
*Example 5.2.* A truck driver packs the beads in bags of 1,000. How many bags make one load? How many bags make a million beads?

*Proof.* A hundred bags of a thousand give $`100\times1{,}000=100{,}000`. That fills one truck. Ten trucks take ten groups of a hundred bags. That makes 1,000 bags. Here is a second way to picture one million. It is a thousand groups of a thousand.

*Lean.* beadBags.
-/

theorem beadBags :
    100*1000 = 100000 ∧ 10*100 = 1000 ∧
    1000*1000 = 1000000 := by decide

/-!
## Peel off a digit

Write a number on a fresh strip. Fold the last digit behind the strip. The digit you covered is the ones digit. The part still showing tells how many full tens you can make. You can do this again to find a digit farther along.

*Example 5.3.* Which digit counts the hundreds in 760,508? Find it by making groups of ten.

*Proof.* First make 76,050 tens. Eight loose ones stay out. The digit at the right was 8.

Next put those tens into groups of ten. They make 7,605 hundreds, with no tens left over. The tens digit was 0. Now put the hundreds into groups of ten. You get 760 thousands and five hundreds left over. The digit in the hundreds place is 5. Point to it on your strip.

*Lean.* peelThree.
-/

theorem peelThree :
    760508 / 10 = 76050 ∧ 760508 % 10 = 8 ∧
    76050 / 10 = 7605 ∧ 76050 % 10 = 0 ∧
    7605 / 10 = 760 ∧ 7605 % 10 = 5 := by decide

/-!
## Could two strips disagree?

*Theorem 5.4.* If two strips show the same positive whole number, their digits must match. Leave off any extra zeros at the front.

*Proof.* Imagine two strips showing the same amount. Bundle the ones in tens. The loose ones must be the same on both strips. If you could leave ten loose, you would still have a bundle to make. The same number of full tens leaves the same loose ones. So the ones digit has to match.

Fold back that digit on both strips. Both now show the same count of full tens. Use the same trick again. Each time you fold, the next digits match and the two amounts left still agree.

When you run out of digits on one strip, nothing is left on the other either. A strip with a nonzero first digit would still have some value. So the strips end together. Every digit matched.

*Lean.* peel, onlyDigits.
-/

def fromRight : List Nat → Nat
  | [] => 0
  | d :: ds => d + 10 * fromRight ds

def neat : List Nat → Prop
  | [] => True
  | d :: ds =>
    d < 10 ∧ fromRight (d :: ds) ≠ 0 ∧ neat ds

theorem peel (d : Nat) (ds : List Nat)
    (digit : d < 10) :
    fromRight (d :: ds) % 10 = d ∧
    fromRight (d :: ds) / 10 = fromRight ds := by
  rw [fromRight]
  omega

theorem onlyDigits (xs ys : List Nat)
    (x : neat xs) (y : neat ys)
    (e : fromRight xs = fromRight ys) :
    xs = ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons b bs => exact (y.2.1 e.symm).elim
  | cons a as ih =>
    cases ys with
    | nil => exact (x.2.1 e).elim
    | cons b bs =>
      have u := peel a as x.1
      have v := peel b bs y.1
      rw [e] at u
      have head := u.1.symm.trans v.1
      have tail := u.2.symm.trans v.2
      rw [head, ih bs x.2.2 y.2.2 tail]

/-!
*Figure 5. A million beads.*

Read the places in three groups. Count the trucks. How many beads would each truck need to carry to make a million?

## Exercises

*Exercise 5.1.* How many tens make a hundred? How many tens make a million? Check both answers by trading back.

*Hint.* Fold away the last zero on each strip. Say the number that is left.

*Solution 5.1.* A hundred has ten tens. A million has 100,000 tens. Check by giving each ten its ten ones back. The counts are $`10\times10=100` and $`100{,}000\times10=1{,}000{,}000`.

*Lean.* countTens.
-/

theorem countTens :
    100/10 = 10 ∧ 1000000/10 = 100000 ∧
    10*10 = 100 ∧ 100000*10 = 1000000 := by decide

/-!
*Exercise 5.2.* In 415,083 find the digit that counts thousands. How much is that digit worth?

*Hint.* Hide the whole group after the comma. Look at the last digit still showing.

*Solution 5.2.* You see 415 full thousands. The last digit of 415 is 5. It stands for five thousands, worth 5,000.

*Lean.* worthFive.
-/

theorem worthFive :
    415083/1000 = 415 ∧ 415%10 = 5 ∧
    5*1000 = 5000 := by decide

/-!
*Exercise 5.3.* Alex writes 090,004. Kim writes 90,004. Do they show different amounts? Which zero could you erase without moving any other digit to a new place?

*Hint.* Line up the two numbers at the right edge.

*Solution 5.3.* Both show ninety thousand four. The extra zero at the far left adds no hundred thousands. Erase just that zero. Keep the three zeros between the 9 and the 4.

*Lean.* leadingZero.
-/

theorem leadingZero :
    fromRight [4,0,0,0,9,0] = 90004 ∧
    fromRight [4,0,0,0,9] = 90004 ∧
    readName 90004 = "ninety thousand four" := by
  decide

/-!
*Exercise 5.4.* A six-digit ticket number reads the same forward and backward if you ignore the comma. It starts with 40. The six digits add to twelve. Find the number.

*Hint.* Draw six places. Copy the first two digits into the last two places in reverse order. What must be true of the two middle digits?

*Solution 5.4.* The last two digits are 04. The two fours use eight of the twelve counts. That leaves four for the middle. The middle digits match, so each is 2. The ticket reads 402,204. Check by reading the digits from either end. Four, zero, two, two, zero, four.

*Lean.* ticket.
-/

theorem ticket (a b c d : Nat)
    (mirror : [4,0,a,b,c,d] = [d,c,b,a,0,4])
    (sum : 4+0+a+b+c+d = 12) :
    [4,0,a,b,c,d] = [4,0,2,2,0,4] ∧
    fromRight [d,c,b,a,0,4] = 402204 := by
  simp at mirror
  simp [fromRight]
  omega

end S4.Places

/-!
# 6. The first place that changes
-/

namespace S4.Estimates

/-!
## A scoreboard full of nines

A game at the fair has two scoreboards. Each has a little window for every digit. The wheels inside the windows spin until the game ends. A bell rings. Both scores stop. Which team won?

Write one score above the other on scrap paper. Line up the ones on the right. Put the tens above the tens and the hundreds above the hundreds. Keep going until every digit has a place. You can cover the small places with a card while you look at the big ones.

*Example 6.1.* The Foxes score 64,892 points. The Owls score 65,013. The higher score wins. Who wins?

*Proof.* Start on the left. Both teams have six ten thousands. Move one place to the right. The Foxes have four thousands and the Owls have five. The Owls are ahead by a whole thousand before we look at the last three digits.

Can the Foxes catch up with their 892 extra points? Even 999 would leave them short. The Owls win.

$$`64{,}892 < 65{,}013`

Read the sign as “is less than.” The small end points to the smaller score.

*Lean.* fairScores.
-/

theorem fairScores :
    64 * 1000 + 892 = 64892 ∧
    65 * 1000 + 13 = 65013 ∧
    64000 + 999 < 65000 ∧ 64892 < 65013 := by
  decide

/-!
*Example 6.2.* Another game ends with 99,999 and 100,000. Which is greater?

*Proof.* Line up the ones. Look at the hundred thousands place. The first score has an empty space there. Read that space as zero. The other score has one hundred thousand. A single point would turn 99,999 into 100,000. The second score is greater. Write $`100{,}000>99{,}999`.

*Lean.* justOnePoint.
-/

theorem justOnePoint :
    99999 + 1 = 100000 ∧ 100000 > 99999 := by
  decide

/-!
## Why the first different digit wins

*Theorem 6.3.* Compare whole numbers with their places lined up. Treat empty places on the left as zeros. Start at the biggest place and walk right. At the first place where the digits differ, the bigger digit wins.

*Proof.* Think of the place you have reached as a bundle size. At the hundreds place each bundle holds a hundred. At the thousands place it holds a thousand. All the places to the left match.

The bigger digit gives at least one more full bundle. The smaller places together hold less than one bundle. Otherwise we would have made another bundle already. Even if the side with fewer bundles gets all those extra ones, it still falls short of the next full bundle.

*Lean.* fullBundleWins.
-/

theorem fullBundleWins (a b size x y : Nat)
    (lead : a < b) (loose : x < size) :
    a * size + x < b * size + y := by
  calc
    _ < (a + 1) * size := by
      rw [Nat.succ_mul]
      omega
    _ ≤ b * size := Nat.mul_le_mul_right size lead
    _ ≤ _ := Nat.le_add_right _ _

/-!
*Example 6.4.* What if the scores read 72,006 and 72,006?

*Proof.* All five windows match, even the two zeros in the middle. Both teams have 72 thousands and six ones. It is a tie. Write $`72{,}006=72{,}006`.

Try reading the scores through a little paper window that shows only the last three digits. Each side shows 006. When you slide the paper away, the same 72 thousands appear on both sides. Adding back the same number keeps the scores equal. You can check a tie this way with any matching pair of beginnings and endings.

*Lean.* tiedScores.
-/

theorem tiedScores (front a b : Nat) :
    72 * 1000 + 6 = 72006 ∧
    (front + a = front + b ↔ a = b) := by
  omega

/-!
*Figure 6. The first different window.*

Hide the last three windows on each scoreboard. Which team is ahead? Uncover the windows and check.

## Exercises

*Exercise 6.1.* Which is smaller, 308,604 or 308,460? Say which place tells you.

*Hint.* Slide your finger past every digit that matches.

*Solution 6.1.* Both start with 308 thousands. Look at the hundreds. Four hundreds are fewer than six hundreds. The smaller number is 308,460. The six in its tens place cannot change the answer.

*Lean.* hundredsDecide.
-/

theorem hundredsDecide :
    308460 < 308604 ∧ 3084 < 3086 ∧
    308460 = 3084 * 100 + 60 ∧
    308604 = 3086 * 100 + 4 := by
  decide

/-!
*Exercise 6.2.* Put these cards in order from least to greatest. The cards say 50,050 and 50,500 and 49,999.

*Hint.* Pick out the smallest card first. Then compare just two cards.

*Solution 6.2.* Four ten thousands come before five. So 49,999 goes first. Of the two cards left, one has zero hundreds and one has five. The order is 49,999 then 50,050 then 50,500.

*Lean.* threeCards.
-/

theorem threeCards :
    49999 < 50050 ∧ 50050 < 50500 ∧
    49999 < 50500 := by
  decide

/-!
*Exercise 6.3.* Two scores start with 81 and 82. Each has three more digits hidden by a curtain. Can you pick a winner without lifting it?

*Hint.* Try giving the first team the biggest ending possible.

*Solution 6.3.* Even 81,999 is less than 82,000. Every ending on the first score leaves it below 82,000. The second team wins whatever its ending is.

*Lean.* curtain.
-/

theorem curtain (x y : Nat) (h : x < 1000) :
    81999 < 82000 ∧ 81000 + x < 82000 + y := by
  omega

/-!
*Exercise 6.4.* A score starts with 42 thousands. The tens digit is seven. The hundreds and ones windows show the same mystery digit. The score is greater than 42,573 and less than 42,576. Find it. Can you do it without trying every digit?

*Hint.* Cover the last two windows on both numbers in the clue. What can you tell about the hundreds?

*Solution 6.4.* Both ends of the clue have five hundreds. Four or fewer would put the score below the first end. Six or more would put it above the other end. The mystery digit must be five. Put five in both windows to get 42,575. It fits between 42,573 and 42,576.

*Lean.* mysteryWindows.
-/

theorem mysteryWindows (d : Nat) (digit : d < 10) :
    let score := 42000 + d * 100 + 70 + d
    (42573 < score ∧ score < 42576) ↔
      d = 5 ∧ score = 42575 := by
  dsimp
  omega

/-!
# 7. Signs along the trail

## Count the gaps

A map shows a straight walking trail. A number under each mark tells how many feet you have walked from the gate. The part of the map you can see starts halfway through the woods. Someone has drawn tiny trees over some of the numbers.

Use a strip of paper for your own number line. Put a mark at each fold. Make sure all the gaps are the same width. On our lines, numbers grow as you walk to the right. Every gap stands for the same amount. We call the amount for one gap the step size.

Give a toy animal the job of walking along your line. Put its front feet on a mark. Lift the animal clear of the paper for each jump. Say the number of the jump only when the front feet land. Try to feel the difference between waiting at a mark and jumping across a gap.

*Example 7.1.* Five marks stand in a row. The first says 1,200 feet. The last says 1,800 feet. How far is one step on the map?

*Proof.* Touch the first mark. Say “start.” Move to the next mark and say “one.” Keep moving until the last mark. You make four moves between the five marks.

From 1,200 to 1,800 is a climb of six hundreds. Share the 600 feet among four equal gaps. Try 150 feet each. Two steps give 300 feet and four give 600. The step size is 150 feet.

*Lean.* trailGaps.
-/

theorem trailGaps (step : Nat) :
    5 - 1 = 4 ∧ 1800 - 1200 = 600 ∧
    2 * 150 = 300 ∧ 4 * 150 = 600 ∧
    (4 * step = 600 ↔ step = 150) := by
  omega

/-!
*Example 7.2.* Find the three numbers under the trees.

*Proof.* Start at 1,200. Add 150 to reach 1,350. Add another 150 to reach 1,500. One more step takes you to 1,650. Those are the missing labels.

Check the last gap too. Add 150 to 1,650 to reach 1,800. A second check starts at 1,800. Walk back two gaps of 150. Taking away 300 brings you to 1,500 in the middle.

*Lean.* hiddenTrees.
-/

theorem hiddenTrees :
    1200 + 150 = 1350 ∧ 1350 + 150 = 1500 ∧
    1500 + 150 = 1650 ∧ 1650 + 150 = 1800 ∧
    1800 - 300 = 1500 := by
  decide

/-!
## Starting in the middle

*Theorem 7.3.* Choose any marked number to start. For a trip to the right, multiply the number of gaps by the step size. Add that much to your starting number. The answer will be the same if you stop for a rest and count the trip in two parts.

*Proof.* Each gap gives you one group of the same size. Count the groups to find how much you gain. You already had the starting number before the first move. Add the gain to it.

Now put a pebble on a mark where you want to rest. Count the gaps before the pebble and then the gaps after it. You used every gap once. There is no extra gap for the rest.

*Lean.* trailStep, restStop.
-/

def mark (start step jumps : Nat) : Nat :=
  start + jumps * step

theorem trailStep (a d n : Nat) :
    mark a d (n + 1) = mark a d n + d := by
  unfold mark
  rw [Nat.succ_mul, Nat.add_assoc]

theorem restStop (a d m n : Nat) :
    mark (mark a d m) d n = mark a d (m + n) := by
  unfold mark
  rw [Nat.add_mul, Nat.add_assoc]

/-!
*Example 7.4.* A different map has one mark at 1,500 and the very next one at 1,550. Will three gaps from 1,500 still take you as far as three gaps on the first map?

*Proof.* Here a gap means fifty feet. Three gaps add 150, reaching 1,650. On the first map three gaps would add 450, reaching 1,950 if you kept going. The new map shows a shorter trip in the same number of gaps.

*Lean.* twoScales.
-/

theorem twoScales :
    1550 - 1500 = 50 ∧
    3 * 50 = 150 ∧ 3 * 150 = 450 ∧
    mark 1500 50 3 = 1650 ∧
    mark 1500 150 3 = 1950 ∧ 1650 < 1950 := by
  decide

/-!
*Figure 7. Four gaps on the trail.*

Start at the first sign. Touch one mark each time you land. How many jumps take you to the last sign?

## Exercises

*Exercise 7.1.* A line starts at 3,400. Each gap means 200. What number goes three gaps to the right?

*Hint.* Write the first label before you count any gaps.

*Solution 7.1.* Three groups of 200 make 600. Start at 3,400 and add 600. You arrive at 4,000.

*Lean.* riverMark.
-/

theorem riverMark :
    3 * 200 = 600 ∧ mark 3400 200 3 = 4000 := by
  decide

/-!
*Exercise 7.2.* A sign says 8,000. Two gaps to its right another says 9,000. Find the mark one gap to the left of 8,000.

*Hint.* Find the step size before you turn around.

*Solution 7.2.* Two gaps cover 1,000. Each gap stands for 500. Walk back 500 from 8,000. The mark says 7,500.

*Lean.* walkBack.
-/

theorem walkBack (step : Nat) :
    (8000 + 2 * step = 9000 ↔ step = 500) ∧
    9000 - 8000 = 1000 ∧
    8000 - 500 = 7500 := by
  omega

/-!
*Exercise 7.3.* Ari labels four marks 400, 500, 600 and 800. The gaps are equal. He got the first three labels right. Fix the last one.

*Hint.* Compare the first jump with the last jump.

*Solution 7.3.* The first two jumps add 100 each. The last adds 200. A single jump from 600 reaches 700. Put 700 in place of 800.

*Lean.* unevenJump.
-/

theorem unevenJump :
    500 - 400 = 100 ∧ 600 - 500 = 100 ∧
    800 - 600 = 200 ∧ 600 + 100 = 700 := by
  decide

/-!
*Exercise 7.4.* A torn map shows seven marks. The second says 2,300. The sixth says 2,500. Only those two labels survived. Can you find the labels at both torn ends?

*Hint.* Count the jumps from mark two to mark six. Where will you need to go backward?

*Solution 7.4.* Four jumps cover 200, so each adds fifty. Go left from the second mark to find 2,250 at the first. Go right from the sixth mark to find 2,550 at the seventh. Check by starting at 2,250. Six jumps of fifty add 300 and land at 2,550.

*Lean.* tornMap.
-/

theorem tornMap (start step : Nat)
    (second : mark start step 1 = 2300)
    (sixth : mark start step 5 = 2500) :
    4 * step = 200 ∧ step = 50 ∧
    start = 2250 ∧ 6 * step = 300 ∧
    mark start step 6 = 2550 := by
  unfold mark at *
  omega

/-!
# 8. Which stop is closer?

## Stops every ten

Imagine a toy train that travels along a number line. Its blue stops are at zero, ten, twenty, thirty and so on. You can set a rider down at any whole number. Where should the rider walk to catch the train?

To round to the nearest ten, choose the closest stop on this line. If you are already at a stop, stay there. If two stops are equally close, we choose the higher number. That last choice is our rule for a tie.

If you have a ruler, use it to draw the little steps. Put a dot at every whole number. Draw a big blue circle at each stop. Let a button be your rider. Try walking the button in both directions. Count how many jumps it takes to reach a blue circle each way. Start over from the rider’s own dot for the second walk.

*Example 8.1.* A rider stands at 327. Which stop should she choose?

*Proof.* The stops on her two sides are 320 and 330. Count down from 327 to 320. That takes seven little steps. Count up from 327 to 330. That takes just three. Three is less than seven, so 327 rounds to 330.

Touch 327 with your finger and trace the shorter walk. The rider goes right, toward the bigger stop.

*Lean.* walkToTen.
-/

def rounded (size n : Nat) : Nat :=
  (n + size / 2) / size * size

theorem walkToTen :
    327 - 320 = 7 ∧ 330 - 327 = 3 ∧
    3 < 7 ∧ rounded 10 327 = 330 := by
  decide

/-!
*Example 8.2.* A pair of friends wait at 324 and 325. Do they walk to the same stop?

*Proof.* At 324 it takes four steps to go back and six to go forward. The first friend goes back to 320. At 325 the walk is five steps either way. The second friend uses our tie rule and goes up to 330. The friends stood just one step apart, yet they go to different stops.

*Lean.* twoFriends.
-/

theorem twoFriends :
    324 - 320 = 4 ∧ 330 - 324 = 6 ∧
    325 - 320 = 5 ∧ 330 - 325 = 5 ∧
    rounded 10 324 = 320 ∧ 325 - 324 = 1 ∧
    rounded 10 325 = 330 := by
  decide

/-!
## Stops every hundred

Now take out a second toy train. This train stops only at zero, one hundred, two hundred and so on. To round to the nearest hundred, choose the closest stop for this train. Use the same tie rule.

*Example 8.3.* Round 325 and 350 to the nearest hundred.

*Proof.* Draw the stops at 300 and 400. Put your pencil halfway between them at 350. Both walks from there take fifty steps. That means 350 rounds up to 400.

Now put a mark at 325. It is 25 steps from 300 and 75 from 400. So 325 rounds to 300. The same rider who walked up to a stop for tens now walks down to a stop for hundreds.

*Lean.* hundredsTrain.
-/

theorem hundredsTrain :
    350 - 300 = 50 ∧ 400 - 350 = 50 ∧
    325 - 300 = 25 ∧ 400 - 325 = 75 ∧
    rounded 100 350 = 400 ∧
    rounded 100 325 = 300 := by
  decide

/-!
## A halfway test

*Theorem 8.4.* Between two neighboring tens, round down before the fifth step from the lower ten. From the fifth step on, round up. For neighboring hundreds, use the fiftieth step instead.

*Proof.* Put a flag halfway across each gap. The ten little steps split into five and five. The hundred little steps split into fifty and fifty. At a flag the walks tie, so the upper stop wins. Move left of a flag. The walk back gets shorter while the walk forward gets longer. Move right of a flag and the walk forward is shorter. That tells you which way to go anywhere in the gap.

*Lean.* beforeFlag, tensFlag, hundredsFlag.
-/

theorem beforeFlag (half k : Nat)
    (h : k ≤ half + half) :
    k < half ↔ k < half + half - k := by
  omega

theorem tensFlag (q r : Nat) (h : r < 10) :
    rounded 10 (q * 10 + r) =
      if r < 5 then q * 10 else (q + 1) * 10 := by
  unfold rounded
  split <;> omega

theorem hundredsFlag (q r : Nat) (h : r < 100) :
    rounded 100 (q * 100 + r) =
      if r < 50 then q * 100 else (q + 1) * 100 := by
  unfold rounded
  split <;> omega

/-!
*Figure 8. Two walks from 325.*

Find the halfway flag on each line. Where is the rider standing? Follow the arrows to the closer stop or use the tie rule.

## Exercises

*Exercise 8.1.* Round 6,743 to the nearest ten. Say how far you move.

*Hint.* Find the ten just below your number.

*Solution 8.1.* From 6,740 to 6,743 is three steps. The next ten is seven steps away. Move back three to 6,740.

*Lean.* shortWalk.
-/

theorem shortWalk :
    6743 - 6740 = 3 ∧ 6750 - 6743 = 7 ∧
    rounded 10 6743 = 6740 := by
  decide

/-!
*Exercise 8.2.* Round 9,950 to the nearest hundred. How many digits are in your answer?

*Hint.* Count up another hundred from 9,900.

*Solution 8.2.* The next hundred is 10,000. The number 9,950 sits halfway from 9,900 to 10,000. Round up to 10,000. A one and four zeros make five digits.

*Lean.* newDigit.
-/

theorem newDigit :
    9900 + 100 = 10000 ∧ 9950 - 9900 = 50 ∧
    10000 - 9950 = 50 ∧ rounded 100 9950 = 10000 ∧
    10 ^ 4 ≤ 10000 ∧ 10000 < 10 ^ 5 := by
  decide

/-!
*Exercise 8.3.* When you round 4,600 to tens and then try the original number with hundreds, which answer is larger?

*Hint.* Look for 4,600 on both train lines.

*Solution 8.3.* There are 460 tens in 4,600 and 46 hundreds in 4,600. It is already a stop on both lines. Both answers are 4,600.

*Lean.* alreadyThere.
-/

theorem alreadyThere :
    460 * 10 = 4600 ∧ 46 * 100 = 4600 ∧
    rounded 10 4600 = 4600 ∧
    rounded 100 4600 = 4600 := by
  decide

/-!
*Exercise 8.4.* A toy robot wants to round 246 to the nearest hundred. It always rounds to tens first. Then it rounds that answer to hundreds. Will the robot get the right answer? Explain the trick.

*Hint.* Where does the first walk leave the robot? Where did it start?

*Solution 8.4.* The robot rounds 246 to 250. Now it stands at the halfway flag. It rounds up to 300. But 246 itself is below that flag. It is only 46 steps from 200 and 54 from 300. The right answer is 200. The first walk moved the robot into a tie!

*Lean.* robotWalk.
-/

theorem robotWalk :
    rounded 10 246 = 250 ∧
    rounded 100 (rounded 10 246) = 300 ∧
    246 - 200 = 46 ∧ 300 - 246 = 54 ∧
    rounded 100 246 = 200 := by
  decide

/-!
# 9. What did the counter really say?

## A screen that rounds

The town pool keeps a count of visits. Each time a swimmer comes through the gate, the little counter at the desk clicks. A big screen outside gives the count rounded to the nearest thousand. A halfway count goes up.

Imagine being the person who changes the screen. When would you need a new number? What would you say to a swimmer who wanted to know the exact count?

Try the two jobs with a friend. One person writes a count on a slip of paper and folds it shut. That person writes the rounded number in big letters on the outside. The other person guesses what the slip could say. Keep your slips. Later you can open them up to check your guesses.

*Example 9.1.* The little counter says 23,680. What should the screen show?

*Proof.* Find the thousands on either side. The gap from 23,000 to 24,000 has a halfway mark at 23,500. From there you have 500 steps back and 500 steps forward.

The count has passed halfway. It is 680 past 23,000 and only 320 short of 24,000. Put 24,000 on the screen.

*Lean.* poolScreen.
-/

theorem poolScreen :
    23500 - 23000 = 500 ∧ 24000 - 23500 = 500 ∧
    23680 - 23000 = 680 ∧ 24000 - 23680 = 320 ∧
    rounded 1000 23680 = 24000 := by
  decide

/-!
## Find the first and last counts

*Example 9.2.* The screen shows 24,000. What is the smallest possible count at the desk? What is the biggest?

*Proof.* Start at 24,000 and walk backward. The halfway mark below is 23,500. That tie goes up to 24,000, so keep it. Just one less, 23,499, goes down to 23,000.

Now walk forward. At 24,500 the tie goes up to 25,000. Leave that number out. Stop one step earlier at 24,499.

Every whole number from 23,500 through 24,499 rounds to 24,000. These possible counts make a range. Both ends belong to it.

*Lean.* screenEdges, screenRange.
-/

theorem screenEdges :
    rounded 1000 23499 = 23000 ∧
    rounded 1000 23500 = 24000 ∧
    rounded 1000 24499 = 24000 ∧
    rounded 1000 24500 = 25000 := by
  decide

theorem screenRange (n : Nat) :
    rounded 1000 n = 24000 ↔
      23500 ≤ n ∧ n ≤ 24499 := by
  unfold rounded
  omega

/-!
*Theorem 9.3.* Pick a whole number of thousands, at least 1,000. The range that rounds to it begins 500 below it and ends 499 above it. Every whole number in that range works. No other whole number works.

*Proof.* Draw the chosen thousand and its neighbors. Each gap has a thousand steps. Put a flag in the middle of each gap. Both flags are 500 steps from the chosen thousand.

The lower flag belongs to our number because ties go up. The upper flag belongs to the next thousand for the same reason. The last count we can keep is one before that flag. Every point between the flags is closer to our thousand than to any other. Beyond either flag some other thousand is closer.

*Lean.* thousandFlags, possibleCounts.
-/

theorem thousandFlags (q : Nat) :
    (q * 1000 + 500) + 500 = (q + 1) * 1000 ∧
    q * 1000 + 499 + 1 = q * 1000 + 500 := by
  omega

theorem possibleCounts (q n : Nat) (h : 0 < q) :
    rounded 1000 n = q * 1000 ↔
      q * 1000 - 500 ≤ n ∧ n ≤ q * 1000 + 499 := by
  unfold rounded
  omega

/-!
## At the start of the season

*Example 9.4.* The screen reads zero. Does that mean nobody has come through the gate yet?

*Proof.* The count begins at zero. It can reach 499 and still round to zero. At 500 visits the screen changes to 1,000. The screen could say zero with one swimmer already through the gate.

Notice the shape of this range. There is no flag to the left of zero for us to use. You cannot have fewer than zero visits, so the first slip in this pile says zero.

*Lean.* openingDay.
-/

theorem openingDay (n : Nat) :
    rounded 1000 1 = 0 ∧
    rounded 1000 500 = 1000 ∧
    (rounded 1000 n = 0 ↔ n ≤ 499) := by
  unfold rounded
  omega

/-!
*Figure 9. One screen with many possible counts.*

Look at the first and last counts in the middle. What happens to the screen one step outside each end?

## Exercises

*Exercise 9.1.* Round 61,049 and 61,904 to thousands. Explain why the order of the last three digits matters.

*Hint.* Read each ending as a number of steps past 61,000.

*Solution 9.1.* The ending 049 means 49 steps. That is short of 500, so 61,049 rounds to 61,000. The ending 904 means 904 steps. That passes 500, so 61,904 rounds to 62,000.

*Lean.* switchedDigits.
-/

theorem switchedDigits :
    61049 - 61000 = 49 ∧ 49 < 500 ∧
    61904 - 61000 = 904 ∧ 904 > 500 ∧
    rounded 1000 61049 = 61000 ∧
    rounded 1000 61904 = 62000 := by
  decide

/-!
*Exercise 9.2.* The screen says 80,000. Could the exact count begin with 79 thousands? Could it begin with 81 thousands?

*Hint.* Write down both ends of the range.

*Solution 9.2.* The possible counts run from 79,500 through 80,499. The very first count starts with 79 thousands. Even the last count is below 81,000.

*Lean.* eitherSide.
-/

theorem eitherSide (n : Nat) :
    80499 < 81000 ∧
    (rounded 1000 n = 80000 ↔
      79500 ≤ n ∧ n ≤ 80499) := by
  unfold rounded
  omega

/-!
*Exercise 9.3.* The desk counter can show counts from zero through 1,000,000. If the screen says 1,000,000, what counts can the desk show?

*Hint.* Check where the counter itself stops.

*Solution 9.3.* The lower tie is 999,500. It rounds up. The screen could keep the same number past a million, but the desk counter stops there. Keep 999,500 through 1,000,000.

*Lean.* deskLimit.
-/

theorem deskLimit (n : Nat) :
    (n ≤ 1000000 ∧ rounded 1000 n = 1000000) ↔
      999500 ≤ n ∧ n ≤ 1000000 := by
  unfold rounded
  omega

/-!
*Exercise 9.4.* The screen shows 37,000. Three friends enter together, one at a time. The screen changes to 38,000 exactly when the third friend comes in. What did the desk counter say just before the first friend entered?

*Hint.* Find the very first number that rounds to 38,000. Then count back.

*Solution 9.4.* The change happens at 37,500. That is the count after the third friend. Count back three steps to 37,497. Check the clicks. The first gives 37,498. The second gives 37,499. Both still round to 37,000. The third gives 37,500, right on the tie.

*Lean.* threeClicks, onlyStart.
-/

theorem threeClicks :
    rounded 1000 37498 = 37000 ∧
    rounded 1000 37499 = 37000 ∧
    rounded 1000 37500 = 38000 ∧
    37500 - 3 = 37497 := by
  decide

theorem onlyStart (n : Nat) :
    (rounded 1000 n = 37000 ∧
     rounded 1000 (n + 1) = 37000 ∧
     rounded 1000 (n + 2) = 37000 ∧
     rounded 1000 (n + 3) = 38000) ↔
       n = 37497 := by
  unfold rounded
  omega

/-!
# 10. Will it all fit?

## A quick estimate

The school fair is almost over. Two teams have collected used tickets in separate tubs. The packing crew wants to put all the tickets in one box. The boxes come in several sizes. Which size should the crew bring?

An estimate is a number you choose to get an idea of the size of an answer. You can make a quick estimate for a sum by rounding the numbers first and adding the easy numbers. The sum is the answer you get when you add.

Pick two questions for the crew. First ask how many tickets there are, more or less. Then ask whether a particular box will work. Think about what could go wrong if the crew has to leave some tickets behind.

*Example 10.1.* One tub has 321 tickets and one has 264. About how many tickets need a ride home?

*Proof.* Round both counts to hundreds. The first count is below 350 and rounds to 300. The second count has passed 250 and rounds to 300 too.

$$`300+300=600`

Say “about 600 tickets.” Keep the word “about” when you tell the packing crew. Rounding took some tickets off the first count and added some to the second.

*Lean.* fairEstimate.
-/

theorem fairEstimate :
    321 < 350 ∧ rounded 100 321 = 300 ∧
    250 < 264 ∧ rounded 100 264 = 300 ∧
    300 + 300 = 600 ∧ 321 + 264 ≠ 600 := by
  decide

/-!
*Example 10.2.* At a different table both tubs hold 349 tickets. The crew brings a box that holds 650. Does the same estimate work for choosing a box?

*Proof.* Each count still rounds to 300, so the estimate is 600 again. That sounds safe. But both counts went down. This time both tubs have 49 more tickets than the easy numbers show.

Two lots of 49 give 98 extra tickets. Add those to 600. There are 698 tickets. The box holds only 650. It will leave 48 tickets on the table!

*Lean.* riskyBox.
-/

theorem riskyBox :
    rounded 100 349 = 300 ∧ 600 ≤ 650 ∧
    349 - 300 = 49 ∧ 49 + 49 = 98 ∧
    600 + 98 = 698 ∧ 349 + 349 = 698 ∧
    650 < 698 ∧ 698 - 650 = 48 := by
  decide

/-!
## A promise you can keep

A lower bound is a number you know the count will reach or pass. An upper bound is a number you know the count will stay at or below. A bound can be exactly right. It can also leave room.

*Theorem 10.3.* If you have bounds for each of two counts, add the lower bounds to get a lower bound for the sum. Add the upper bounds to get an upper bound for the sum.

*Proof.* Imagine making a little pile from each tub with just the number of tickets in its lower bound. Each tub has enough to make its pile. Put the piles together. You have at least that many tickets.

For the upper bounds, imagine giving each tub a row of spaces equal to its upper bound. Every ticket has room. The two rows together have enough spaces for all the tickets, even if some spaces stay empty.

*Lean.* totalBounds.
-/

theorem totalBounds (a b x y u v : Nat)
    (first : a ≤ x ∧ x ≤ u)
    (second : b ≤ y ∧ y ≤ v) :
    a + b ≤ x + y ∧ x + y ≤ u + v := by
  omega

/-!
*Example 10.4.* Go back to 321 and 264 tickets. Cover both ones digits. Can you promise that 600 spaces will be enough?

*Proof.* The first count could be anything from 320 to 329. The next could be anything from 260 to 269. Add the smallest counts to get 580. The biggest counts add to 598. Even that fits in 600 spaces. You can promise the crew that 600 spaces will do.

*Lean.* coveredOnes.
-/

theorem coveredOnes (x y : Nat)
    (hx : x < 10) (hy : y < 10) :
    320 + 260 = 580 ∧ 329 + 269 = 598 ∧
    580 ≤ (320 + x) + (260 + y) ∧
    (320 + x) + (260 + y) ≤ 598 ∧ 598 ≤ 600 := by
  omega

/-!
*Figure 10. Tickets with a digit hidden.*

Fill both windows with zeros. Then try nines. Which total helps you choose a box that is sure to fit?

## Exercises

*Exercise 10.1.* Estimate the sum of 1,960 and 3,020 by rounding each number to the nearest thousand first.

*Hint.* Pick a nearby thousand for each number.

*Solution 10.1.* The first rounds up to 2,000. The second rounds down to 3,000. That makes about 5,000 altogether.

*Lean.* shipmentEstimate.
-/

theorem shipmentEstimate :
    rounded 1000 1960 = 2000 ∧
    rounded 1000 3020 = 3000 ∧
    2000 + 3000 = 5000 := by
  decide

/-!
*Exercise 10.2.* One shelf holds at least 140 books. Another holds at least 170. Can 300 empty spaces hold them all?

*Hint.* Try the smallest possible counts.

*Solution 10.2.* Even 140 and 170 add to 310. That is ten more than 300. There are too many books.

*Lean.* bookSpaces.
-/

theorem bookSpaces (x y : Nat)
    (hx : 140 ≤ x) (hy : 170 ≤ y) :
    140 + 170 = 310 ∧ 310 - 300 = 10 ∧
    300 < x + y := by
  omega

/-!
*Exercise 10.3.* Two groups each have 151 children. Round each to hundreds. Could your estimate be too big?

*Hint.* Compare each group with the halfway mark at 150.

*Solution 10.3.* Both groups round up to 200. The estimate is 400. Two groups of 150 make 300. Add one child for each group. The real count is 302, smaller than the estimate.

*Lean.* bothUp.
-/

theorem bothUp :
    rounded 100 151 = 200 ∧ 200 + 200 = 400 ∧
    150 + 150 = 300 ∧ 300 + 2 = 302 ∧
    151 + 151 = 302 ∧ 302 < 400 := by
  decide

/-!
*Exercise 10.4.* Two new three-digit ticket counts start with 32 and 26. Both have the same hidden ones digit. The crew says the sum is either 593 or 594. Both are between 580 and 598. Which can it be? Find both counts.

*Hint.* Start at 320 and 260. Add the same number to each. What happens to the sum?

*Solution 10.4.* Start at 580. Each time the hidden digit grows by one, the sum grows by two. Six more on each side gives 592. Seven more gives 594. We skip right over 593. The digit must be seven. The counts are 327 and 267, making 594 tickets.

*Lean.* pairJump, ticketRiddle.
-/

theorem pairJump (d : Nat) :
    (320 + (d + 1)) + (260 + (d + 1)) =
      (320 + d) + (260 + d) + 2 := by
  omega

theorem ticketRiddle (d : Nat) :
    let total := (320 + d) + (260 + d)
    580 < 593 ∧ 594 < 598 ∧
    326 + 266 = 592 ∧ 327 + 267 = 594 ∧
    total ≠ 593 ∧ (total = 594 ↔ d = 7) := by
  dsimp
  omega

end S4.Estimates

/-!
# 11. A little one above the line
-/

namespace S4.Calculations

/-!
Two school teams are counting paper stars for a festival. Their totals are on different slips of paper. Would you line up the first digits or the last digits to add the counts?

Try writing one digit in each square on a sheet of grid paper. Leave a little room above the numbers. That space will come in handy when a column has ten or more of something in it.

## Give each place a column

*Example 11.1.* The first team made 2,341 stars on Monday and 526 on Tuesday. It made 2,867 stars in those two days.

*Proof.* Put the six ones under the one. Put the two tens under the four tens and the five hundreds under the three hundreds. There are no thousands in 526, so leave that spot empty.

$$`\begin{array}{rrrrr} &2&3&4&1\\ +& &5&2&6\\ \hline &2&8&6&7 \end{array}`

Start at the right. One and six make seven ones. Four and two make six tens. Three and five make eight hundreds. Keep the two thousands. Read the bottom row as $`2{,}867`.

*Lean.* paperStars.
-/

theorem paperStars :
    1+6 = 7 ∧ 4+2 = 6 ∧ 3+5 = 8 ∧
    2341 + 526 = 2867 := by
  decide +kernel

/-!
## Carry a group to the left

*Example 11.2.* The other team made 3,786 stars on Monday and 647 on Tuesday. Its total is 4,433.

*Proof.* Look at the ones. Six plus seven makes thirteen. Write the three ones below the line. Put a little one above the tens. It stands for the new ten. Moving a group like this is called carrying.

$$`\begin{array}{rrrrr} &\scriptstyle 1&\scriptstyle 1&\scriptstyle 1&\\ &3&7&8&6\\ +& &6&4&7\\ \hline &4&4&3&3 \end{array}`

Add eight tens, four tens and the new ten. Thirteen tens give three tens to write down and one hundred to carry.

Seven hundreds, six hundreds and the new hundred make fourteen hundreds. Write four hundreds and carry one thousand. Three thousands plus that new thousand give four thousands. Read $`4{,}433`.

*Lean.* chainOfCarries.
-/

theorem chainOfCarries :
    6 + 7 = 13 ∧ 8 + 4 + 1 = 13 ∧
    7 + 6 + 1 = 14 ∧ 3 + 1 = 4 ∧
    3786 + 647 = 4433 := by
  decide +kernel

/-!
*Theorem 11.3.* When adding two numbers, a column needs at most one carry to the next place, even if a carry came in.

*Proof.* The biggest digit in either number is nine. Even with one extra, the most we could get is $`9+9+1=19`. That is one group of ten and nine left. We would need twenty to make two groups of ten.

Trading the ten does not change the total. The next place gains one group worth ten of the place we just left. We keep all the ones that did not go into the group.

*Lean.* oneCarry, carryTrade.
-/

theorem oneCarry (x y c : Nat) (a : x ≤ 9)
    (b : y ≤ 9) (e : c ≤ 1) :
    x+y+c ≤ 19 ∧ (x+y+c)/10 ≤ 1 ∧
    (10 ≤ x+y+c → x+y+c-10 ≤ 9) := by
  omega

theorem carryTrade (higher here : Nat)
    (h : 10 ≤ here) :
    10*higher + here =
      10*(higher+1) + (here-10) := by
  omega

/-!
*Example 11.4.* A carry can start a brand new column. Add $`9{,}999+1`.

*Proof.* Nine ones and one more make ten. Write zero ones and carry a ten. Each new carry meets another nine. Each time, write zero and carry one to the left. The last carry lands in a new column, the ten-thousands place. You get $`10{,}000`.

*Lean.* newColumn.
-/

theorem newColumn :
    9+1 = 10 ∧ 99+1 = 100 ∧
    999+1 = 1000 ∧ 9999+1 = 10000 := by
  decide +kernel

/-!
*Figure 11. Follow the little ones.*

Start at the right. Follow each orange arrow to the next carry. What is each little one worth in its new place?

## Exercises

*Exercise 11.1.* Add $`5{,}203+74`. Which digit goes under the zero?

*Hint.* Say the value of the seven in 74.

*Solution 11.1.* Put the seven tens under the zero tens. Put four under three. You get seven ones and seven tens. Keep the two hundreds and five thousands. The answer is $`5{,}277`.

*Lean.* underZero.
-/

theorem underZero :
    3+4 = 7 ∧ 0+7 = 7 ∧ 5203+74 = 5277 := by
  decide +kernel

/-!
*Exercise 11.2.* A counter reads 28,965. It goes up by 135. What does it show now?

*Hint.* Remember the new ten when you add six tens and three tens.

*Solution 11.2.* Five and five make ten. Six, three and the carry make ten again. Nine, one and the next carry make eleven hundreds. Write one hundred and carry one thousand. The eight becomes nine. The display reads $`29{,}100`.

*Lean.* counterTurns.
-/

theorem counterTurns :
    5+5 = 10 ∧ 6+3+1 = 10 ∧ 9+1+1 = 11 ∧
    8+1 = 9 ∧ 28965+135 = 29100 := by
  decide +kernel

/-!
*Exercise 11.3.* Ali says $`4{,}358+267=4{,}525`. Which carry went missing?

*Hint.* Compare the hundreds before you look at the thousands.

*Solution 11.3.* Eight and seven make fifteen. Five tens plus six tens plus the carry make twelve tens. Ali wrote two tens but missed the new hundred. Three hundreds plus two plus one give six hundreds. The sum is $`4{,}625`, one hundred more than Ali wrote.

*Lean.* missingHundred.
-/

theorem missingHundred :
    8+7 = 15 ∧ 5+6+1 = 12 ∧ 3+2+1 = 6 ∧
    4358+267 = 4625 ∧ 4525+100 = 4625 := by
  decide +kernel

/-!
*Exercise 11.4.* A drop of paint hides one digit in each number. Can you find both?

$$`\begin{array}{rrrrr} &1&7&\square&6\\ +& &\square&5&7\\ \hline &2&3&0&3 \end{array}`

*Hint.* A zero in the answer can be a clue about a carry.

*Solution 11.4.* Six and seven make thirteen. Carry one. The hidden tens digit plus five plus that one must make ten to end in zero. The digit is four. Seven hundreds plus the next hidden digit plus one must make thirteen hundreds. The digit is five. Check $`1{,}746+557=2{,}303`.

*Lean.* paintDrop.
-/

theorem paintDrop :
    4+5+1 = 10 ∧ 7+5+1 = 13 ∧
    1746+557 = 2303 ∧
    ∀ x y : Nat, x ≤ 9 → y ≤ 9 →
      (1706+10*x)+(100*y+57) = 2303 →
      x = 4 ∧ y = 5 := by
  refine ⟨rfl,rfl,rfl,?_⟩
  intro x y a b e
  omega

/-!
# 12. A trade across zeros

Imagine a store that sells game tokens. A tube holds ten tokens. A box holds ten tubes. A crate holds ten boxes. You can open a crate, a box or a tube whenever you need smaller groups.

Draw a place chart for the store. Write crates in the thousands column, boxes in the hundreds, tubes in the tens and loose tokens in the ones. What could you open if the last three columns were empty?

## Look one place at a time

*Example 12.1.* The store has 7,583 tokens. It sends 2,341 to a fair. There are 5,242 tokens left.

*Proof.* Line up the ones, then check that the tens, hundreds and thousands match up too.

$$`\begin{array}{rrrrr} &7&5&8&3\\ -&2&3&4&1\\ \hline &5&2&4&2 \end{array}`

Take one loose token from three. Two remain. Take four tubes from eight. Four remain. Take three boxes from five. Two remain. Take two crates from seven. Five remain. Read the answer as $`5{,}242`.

*Lean.* tokenStore.
-/

theorem tokenStore :
    3-1 = 2 ∧ 8-4 = 4 ∧ 5-3 = 2 ∧ 7-2 = 5 ∧
    7583-2341 = 5242 := by
  decide +kernel

/-!
## Travel across two zeros

*Example 12.2.* Another store has 5,002 tokens. An order for 1,764 leaves 3,238.

*Proof.* Try to take four loose tokens. You have only two. Look for a tube to open. No tubes! Look for a box. No boxes either!

Go to the crates. Open one of the five. Keep four crates and take out ten boxes. Open one of those boxes. Keep nine boxes and take out ten tubes. Open one tube. Keep nine tubes and put ten more tokens beside the two loose ones.

Check the new groups before sending anything away.

$$`4{,}000+900+90+12=5{,}002`

Now use those counts in the top row. The twelve sits together in the ones column.

$$`\begin{array}{rrrrr} &4&9&9&12\\ -&1&7&6&4\\ \hline &3&2&3&8 \end{array}`

Twelve take away four leaves eight. Nine tens take away six tens leaves three tens. Nine hundreds take away seven hundreds leaves two hundreds. Four thousands take away one thousand leaves three thousands. That gives $`3{,}238`.

*Lean.* crossZeros.
-/

theorem crossZeros :
    5002 = 4000+10*100+2 ∧
    5002 = 4000+900+10*10+2 ∧
    5002 = 4000+900+90+12 ∧
    12-4 = 8 ∧ 9-6 = 3 ∧ 9-7 = 2 ∧ 4-1 = 3 ∧
    5002-1764 = 3238 := by
  decide +kernel

/-!
*Theorem 12.3.* If you have a group to open, you can trade one group for ten of the next smaller kind. Keep the total the same by changing both counts.

*Proof.* Mark the group you plan to open. The count of big groups goes down by one. Ten smaller groups come out, so the smaller count goes up by ten. One ten came off the chart, and ten ones took its place. They are worth the same amount.

That is why a zero in the middle can turn into a nine. It receives ten groups and passes one along to be opened.

*Lean.* openGroup, middleNine.
-/

theorem openGroup (big small : Nat)
    (haveOne : 0 < big) :
    10*big+small = 10*(big-1)+(small+10) := by
  omega

theorem middleNine (left right : Nat)
    (h : 0 < left) :
    100*left + right =
      100*(left-1) + 10*9 + (right+10) := by
  omega

/-!
## Undo the order

*Theorem 12.4.* If you can fill an order, add the order to what remains to check your subtraction. Only the right answer gives back the starting amount.

*Proof.* Put the tokens you sent away beside the ones you kept. Together they are all the tokens you started with. If your answer were too small, putting the order back would still leave you short. If it were too big, you would have extra tokens.

For the second store, the check is $`3{,}238+1{,}764=5{,}002`.

*Lean.* orderCheck, undoOrder.
-/

theorem orderCheck : 3238+1764 = 5002 := by
  decide +kernel

theorem undoOrder (start sent answer : Nat)
    (enough : sent ≤ start) :
    answer + sent = start ↔ answer = start-sent := by
  omega

/-!
*Figure 12. Opening the next group.*

Read down the chart. Which place gives up one group at each step? Count the groups in the last row before you subtract.

## Exercises

*Exercise 12.1.* Find $`3{,}040-685`. Which group do you open first?

*Hint.* Look at the four in the tens place.

*Solution 12.1.* Open one ten to get ten ones. Three tens remain. To take away eight tens, open a thousand and then one of the new hundreds. You now have two thousands, nine hundreds, thirteen tens and ten ones. Subtract to get $`2{,}355`.

*Lean.* firstTube.
-/

theorem firstTube :
    3040 = 3000+30+10 ∧
    3040 = 2000+900+13*10+10 ∧
    10-5 = 5 ∧ 13-8 = 5 ∧ 9-6 = 3 ∧
    3040-685 = 2355 := by
  decide +kernel

/-!
*Exercise 12.2.* Nora writes $`6{,}000-358=5{,}742`. Test her answer and fix it.

*Hint.* Add 358 back. How far off is the total?

*Solution 12.2.* Adding back gives $`5{,}742+358=6{,}100`. That is one hundred too high. Take a hundred off Nora's answer. Now $`5{,}642+358=6{,}000`. The difference is $`5{,}642`.

*Lean.* noraCheck.
-/

theorem noraCheck :
    5742+358 = 6100 ∧ 6100-6000 = 100 ∧
    5742-100 = 5642 ∧ 5642+358 = 6000 ∧
    6000-358 = 5642 := by
  decide +kernel

/-!
*Exercise 12.3.* After a sale of 2,908 tokens, a shop has 4,092 left. How many were there before?

*Hint.* Run the sale backward.

*Solution 12.3.* Add the sale to the tokens left. Eight and two give ten ones. The carried ten joins nine tens to make one hundred. The hundreds then make a thousand. The shop started with $`7{,}000` tokens.

*Lean.* beforeSale.
-/

theorem beforeSale :
    8+2 = 10 ∧ 9+1 = 10 ∧
    2908+4092 = 7000 ∧ 7000-2908 = 4092 := by
  decide +kernel

/-!
*Exercise 12.4.* An order slip has two holes. What digits belong in the holes?

$$`\begin{array}{rrrrr} &6&0&0&\square\\ -&2&\square&3&8\\ \hline &3&2&6&8 \end{array}`

*Hint.* Try adding upward. Start with eight plus eight.

*Solution 12.4.* Sixteen ones put six in the top hole. Carry one. Six tens plus three tens plus one give ten tens. Carry one again. Two hundreds plus the hidden hundreds plus one must make ten hundreds. The missing digit is seven. Check $`6{,}006-2{,}738=3{,}268`.

*Lean.* slipHoles.
-/

theorem slipHoles :
    8+8 = 16 ∧ 6+3+1 = 10 ∧ 2+7+1 = 10 ∧
    6006-2738 = 3268 ∧
    ∀ x y : Nat, x ≤ 9 → y ≤ 9 →
      6000+x-(2038+100*y) = 3268 →
      x = 6 ∧ y = 7 := by
  refine ⟨rfl,rfl,rfl,rfl,?_⟩
  intro x y a b e
  omega

/-!
# 13. Riding the place chart

Draw a place chart with columns from the ones up to the hundred thousands. Make a little card for each digit in 407. Set the cards in the hundreds, tens and ones columns.

Now slide all three cards one place to the left. Follow the seven with your finger. What is it worth in its new home? What should go in the empty spot at the right?

## Ten times as much

*Example 13.1.* One roll has 407 labels. Ten rolls have 4,070 labels. A hundred rolls have 40,700. A thousand rolls have 407,000.

*Proof.* In each roll there are four hundreds, no tens and seven ones. Ten rolls give forty hundreds and seventy ones. Forty hundreds make four thousands. Seventy ones make seven tens. The empty ones place needs a zero.

Make ten groups of ten rolls for a hundred rolls. Move the digits one more place to the left. For a thousand rolls, make ten groups of a hundred and move once more.

$$`\begin{aligned} 10\times407&=4{,}070\\ 100\times407&=40{,}700\\ 1{,}000\times407&=407{,}000 \end{aligned}`

*Lean.* labelRolls.
-/

theorem labelRolls :
    407 = 4*100+7 ∧ 10*407 = 40*100+70 ∧
    10*407 = 4070 ∧ 100*407 = 40700 ∧
    1000*407 = 407000 := by
  decide +kernel

/-!
*Theorem 13.2.* For whole numbers, multiplying by ten moves each digit one place to the left and leaves a zero in the ones place. Two such moves multiply by a hundred. Three multiply by a thousand.

*Proof.* Take ten copies of a number. Each one in the first copy has a partner in every other copy. Together they make a ten. In just the same way, ten copies of a ten make a hundred. Ten copies of a hundred make a thousand. Every group goes up one place. No loose ones remain.

Two moves give ten groups of ten copies, or a hundred copies. A third gives ten groups of those hundred copies. That makes a thousand copies.

*Lean.* tenMoves, repeatMoves.
-/

theorem tenMoves (higher ones : Nat) :
    10*(10*higher + ones) =
      100*higher + 10*ones ∧
    (10*(10*higher + ones)) % 10 = 0 := by
  omega

theorem repeatMoves (n : Nat) :
    10*(10*n) = 100*n ∧
    10*(10*(10*n)) = 1000*n := by
  omega

/-!
## How many full packs?

*Example 13.3.* A printer has 37,426 labels. Pack them in tens, hundreds or thousands. How many packs can you fill each way?

*Proof.* For tens, leave the last digit, six, outside the full packs. The other digits read 3,742. Check the count by putting everything back together.

$$`3{,}742\times10+6=37{,}426`

For hundreds, leave the last two digits together. They say twenty-six. That leaves 374 full packs. For thousands, the last three digits give 426 loose labels. There are 37 full packs.

$$`\begin{aligned} 374\times100+26&=37{,}426\\ 37\times1{,}000+426&=37{,}426 \end{aligned}`

In each check, the loose labels are too few for another pack.

*Lean.* threePackSizes.
-/

theorem threePackSizes :
    37426 / 10 = 3742 ∧ 37426 % 10 = 6 ∧
    37426 / 100 = 374 ∧ 37426 % 100 = 26 ∧
    37426 / 1000 = 37 ∧ 37426 % 1000 = 426 ∧
    3742*10+6 = 37426 ∧ 374*100+26 = 37426 ∧
    37*1000+426 = 37426 := by
  decide +kernel

/-!
*Theorem 13.4.* For division by 10, 100 or 1,000, set aside one, two or three digits on the right. They give the remainder. The places on the left give the quotient. Use zero if no places are left.

*Proof.* In a place chart, the places starting at tens count whole tens. The only place below them holds at most nine ones. For hundreds, the two smaller places can hold at most 99. For thousands, the three smaller places can hold at most 999.

Each time the part set aside is smaller than one full pack. The full packs and the loose part make the number you started with. That passes both division checks.

*Lean.* readPacks, lastPlaces.
-/

theorem readPacks (packs size loose : Nat)
    (h : loose < size) :
    (packs*size+loose) / size = packs ∧
    (packs*size+loose) % size = loose := by
  constructor
  · apply Nat.div_eq_of_lt_le
    · omega
    · rw [Nat.succ_mul]
      omega
  · rw [Nat.add_comm, Nat.mul_comm packs,
        Nat.add_mul_mod_self_left]
    exact Nat.mod_eq_of_lt h

theorem lastPlaces (q a b c : Nat)
    (x : a ≤ 9) (y : b ≤ 9) (z : c ≤ 9) :
    (q*10+c) / 10 = q ∧
    (q*100+10*b+c) / 100 = q ∧
    (q*1000+100*a+10*b+c) / 1000 = q ∧
    (q*1000+100*a+10*b+c) % 1000 =
      100*a+10*b+c := by
  omega

/-!
*Figure 13. Follow the seven.*

Put a finger on the seven. Where does it go each time you multiply by ten? Look for the zero that was there from the start.

## Exercises

*Exercise 13.1.* A packet has 306 stamps. Find the total in 100 packets. Which zero was already in 306?

*Hint.* Follow the six first.

*Solution 13.1.* The six moves to the hundreds place. The old zero moves to the thousands place, between the three and the six. The two new zeros fill the tens and ones. You get $`100\times306=30{,}600`.

*Lean.* stampZero.
-/

theorem stampZero :
    100*306 = 30600 ∧ 30600 / 1000 % 10 = 0 ∧
    30600 / 100 % 10 = 6 ∧ 30600 % 100 = 0 := by
  decide +kernel

/-!
*Exercise 13.2.* Divide $`8{,}005` by $`100`. Does the answer have five or fifty left over?

*Hint.* Read the last two places as tens and ones.

*Solution 13.2.* The last two digits are zero and five. Zero tens and five ones make five. You get 80 full hundreds with five left. Check $`80\times100+5=8{,}005`.

*Lean.* fiveLeft.
-/

theorem fiveLeft :
    8005 / 100 = 80 ∧ 8005 % 100 = 5 ∧
    80*100+5 = 8005 := by
  decide +kernel

/-!
*Exercise 13.3.* A giant box holds 1,000 cards. How many can you fill with 947 cards? What if you get 53 more?

*Hint.* Keep every card that does not fit in a full box.

*Solution 13.3.* You start with zero full boxes and 947 loose cards. Adding 53 gives 1,000. Now you have one full box and none left over.

*Lean.* giantBox.
-/

theorem giantBox :
    947 / 1000 = 0 ∧ 947 % 1000 = 947 ∧
    947+53 = 1000 ∧ 1000 / 1000 = 1 ∧
    1000 % 1000 = 0 := by
  decide +kernel

/-!
*Exercise 13.4.* A printer fills 68 packs of a hundred stickers. From the loose stickers she fills three packs of ten. Seven singles remain. How many stickers did she print? How many full packs of ten could she make if she opened every hundred?

*Hint.* How many tens come from each hundred?

*Solution 13.4.* The large packs give 6,800 stickers. Add thirty and seven to get 6,837. Opening each hundred gives ten tens. The 68 hundreds give 680 tens. Add the three small packs. That makes 683 packs of ten with seven singles left.

*Lean.* stickerPrinter.
-/

theorem stickerPrinter :
    68*100 = 6800 ∧ 68*100+3*10+7 = 6837 ∧
    68*10+3 = 683 ∧
    6837 / 10 = 683 ∧ 6837 % 10 = 7 := by
  decide +kernel

/-!
# 14. Multiply one column at a time

A wildlife club is sending out seed packets. Each school gets the same number of packets. You could add a long list of equal numbers to find the total. Or you could count all the ones together, then all the tens, then all the hundreds.

Keep a pencil handy for small carry marks. Before you write a carry, say its name. Is it two tens, two hundreds or two thousands?

## Start with the ones

*Example 14.1.* Three schools get 212 packets each. They get 636 packets in all.

*Proof.* Think of three groups of 212. Each group has two ones, one ten and two hundreds. Three groups of two ones give six ones. Three groups of one ten give three tens. Three groups of two hundreds give six hundreds.

Here is a short way to write the work. The three underneath tells how many groups of the top number to use.

$$`\begin{array}{rrrr} &2&1&2\\ \times& & &3\\ \hline &6&3&6 \end{array}`

Read the answer as $`3\times212=636`.

*Lean.* schoolPackets.
-/

theorem schoolPackets :
    3*2 = 6 ∧ 3*1 = 3 ∧ 3*200 = 600 ∧
    3*212 = 636 := by
  decide +kernel

/-!
## Multiply first, then add the carry

*Example 14.2.* Six schools each ask for 2,478 seeds. The club needs 14,868 seeds.

*Proof.* Start with $`6\times8=48` ones. Write eight ones and carry four tens.

Now multiply the seven tens by six. You get forty-two tens. Add the four tens waiting above that column. You have forty-six tens. Write six tens and carry four hundreds.

$$`\begin{array}{rrrrrr} & &\scriptstyle 2&\scriptstyle 4&\scriptstyle 4&\\ & &2&4&7&8\\ \times& & & & &6\\ \hline &1&4&8&6&8 \end{array}`

Six groups of four hundreds give twenty-four hundreds. Add the four you carried. That makes twenty-eight hundreds. Write eight and carry two thousands.

Six groups of two thousands give twelve thousands. Add the last two thousands to get fourteen thousands. Write both digits at the left. The answer is $`14{,}868`.

*Lean.* sixSchools.
-/

theorem sixSchools :
    6*8 = 48 ∧ 6*7+4 = 46 ∧
    6*4+4 = 28 ∧ 6*2+2 = 14 ∧
    6*2478 = 14868 := by
  decide +kernel

/-!
*Theorem 14.3.* In each column, multiply the digit by the number of groups. Add the carry just once. Keep the ones of that count in the column and carry its tens one place left.

*Proof.* Imagine the school bags side by side. Each bag supplies its own copy of the digit. Count all the copies by multiplying. The carry came from counting the smaller things in all the bags together. It is one pile for the whole club. Add that pile once.

Group the result in tens. Every full ten belongs one place to the left. The part left over stays in this column. Counting the tens and that part together gives back everything you had.

*Lean.* multiplyColumn.
-/

theorem multiplyColumn (k left digit carry : Nat) :
    k*(10*left+digit)+carry =
      10*(k*left+(k*digit+carry)/10) +
        (k*digit+carry)%10 := by
  have h := Nat.div_add_mod (k*digit+carry) 10
  rw [Nat.mul_add k, Nat.mul_left_comm k 10,
      Nat.mul_add 10]
  omega

/-!
*Example 14.4.* A zero in the top number can still give a nonzero digit in the answer. Find $`5\times204`.

*Proof.* Five groups of four make twenty. Write zero and carry two tens. Five groups of zero tens give zero tens, but the two carried tens are still there. Write two. Five groups of two hundreds give ten hundreds. The result is $`1{,}020`.

*Lean.* waitingTens.
-/

theorem waitingTens :
    5*4 = 20 ∧ 5*0+2 = 2 ∧ 5*2 = 10 ∧
    5*204 = 1020 := by
  decide +kernel

/-!
*Figure 14. The waiting four.*

Find the little four above the seven. When does it join the count? Follow the tens column from the top to the answer.

## Exercises

*Exercise 14.1.* A garden has four beds. Each bed has 326 bulbs. How many bulbs are there?

*Hint.* Which place gets the two you carry from twenty-four?

*Solution 14.1.* Four sixes make twenty-four. Carry two tens. Four twos and two more give ten tens. Write zero and carry one hundred. Four threes and one more give thirteen hundreds. The beds hold $`1{,}304` bulbs.

*Lean.* gardenBeds.
-/

theorem gardenBeds :
    4*6 = 24 ∧ 4*2+2 = 10 ∧ 4*3+1 = 13 ∧
    4*326 = 1304 := by
  decide +kernel

/-!
*Exercise 14.2.* Nina works out $`3\times128`. She gets twenty-four ones and carries two tens. Then she writes $`3\times(2+2)` for the tens. Help her fix it.

*Hint.* Were there two extra tens in every bag?

*Solution 14.2.* Nina's step would give twelve tens. There are three groups of two tens and only one carry of two tens. Use $`3\times2+2=8`. The hundreds give three. The answer is $`384`.

*Lean.* threeBags.
-/

theorem threeBags :
    3*8 = 24 ∧ 3*(2+2) = 12 ∧ 3*2+2 = 8 ∧
    3*1 = 3 ∧ 3*128 = 384 := by
  decide +kernel

/-!
*Exercise 14.3.* Is $`7\times1{,}998` just above or just below 14,000? Find the exact answer without seven long additions.

*Hint.* Imagine putting two more seeds into each group.

*Solution 14.3.* Seven groups of 2,000 give 14,000. We put in fourteen extra seeds, two in each group. Take those fourteen back out. The real answer is $`13{,}986`, just below 14,000.

*Lean.* almostTwoThousand.
-/

theorem almostTwoThousand :
    1998+2 = 2000 ∧ 7*2000 = 14000 ∧
    7*2 = 14 ∧ 14000-14 = 13986 ∧
    7*1998 = 13986 ∧ 13986 < 14000 := by
  decide +kernel

/-!
*Exercise 14.4.* The same digit belongs in both squares. Can you find it?

$$`4\times3\square7=1{,}\square48`

*Hint.* After the ones, you carry two. Which fours facts end in two before you add that carry?

*Solution 14.4.* Four sevens give twenty-eight. The tens need a four at the end after adding two. Try $`4\times3=12` or $`4\times8=32`.

With three, $`4\times337=1{,}348`. Both squares are three. With eight, $`4\times387=1{,}548`. The second square would be five. Only three works.

*Lean.* twinSquares.
-/

theorem twinSquares :
    4*7 = 28 ∧ 4*3 = 12 ∧ 4*8 = 32 ∧
    4*337 = 1348 ∧ 4*387 = 1548 ∧
    ∀ d : Nat, d ≤ 9 →
      4*(307+10*d) = 1048+100*d → d = 3 := by
  refine ⟨rfl,rfl,rfl,rfl,rfl,?_⟩
  intro d a e
  omega

/-!
# 15. Share the biggest groups first

Four classrooms are sharing a delivery of pencils. There are crates of a thousand, boxes of a hundred, bundles of ten and single pencils. You want every room to have the same number of pencils.

Where would you start? You could open every crate and count out single pencils. Before you do, see how many whole crates you can give each room.

## A short way to write the sharing

*Example 15.1.* Share 6,432 pencils among four rooms. Each room gets 1,608.

*Proof.* Start on the left. Share the six thousands. Each room gets one thousand. Open the two crates left over. They give twenty hundreds. Put them beside the four hundreds already there.

Share the 24 hundreds. Each room gets six hundreds. All the hundreds have been shared.

Now there are three tens for four rooms. No room gets a whole ten at this step. Write a zero in the tens place of the answer. Open the three bundles. Their thirty ones join the two ones to make 32. Each room gets eight ones.

$$`\begin{array}{r|rrrr} &1&6&0&8\\ \hline 4&6&{\scriptstyle 2}4&3&{\scriptstyle 3}2 \end{array}`

This is called short division. The little two beside the four reminds you to share 24 hundreds. The little three beside the two means share 32 ones. Check with $`4\times1{,}608=6{,}432`.

*Lean.* classroomPencils.
-/

theorem classroomPencils :
    6 / 4 = 1 ∧ 6 % 4 = 2 ∧ 10*2+4 = 24 ∧
    24 / 4 = 6 ∧ 24 % 4 = 0 ∧
    3 / 4 = 0 ∧ 3 % 4 = 3 ∧ 10*3+2 = 32 ∧
    32 / 4 = 8 ∧ 6432 / 4 = 1608 ∧
    4*1608 = 6432 := by
  decide +kernel

/-!
*Theorem 15.2.* To move one place right in short division, turn each leftover into ten smaller pieces. Add the next digit. Share that new amount among the same number of groups.

*Proof.* Keep what each group already has. In the smaller place, that share is worth ten times its old count. Open just the groups you could not share. Each gives ten things in the smaller place. The next digit tells how many more are waiting there.

Share these together. Put the new share beside the old one. Everything is now either in an equal share or in the new leftover pile. There are too few in that pile for another round.

*Lean.* shareNextPlace.
-/

theorem shareNextPlace (n d q r x : Nat)
    (positive : 0 < d) (step : n = d*q+r)
    (small : r < d) (digit : x < 10) :
    (10*n+x)/d = 10*q+(10*r+x)/d ∧
    (10*n+x)%d = (10*r+x)%d ∧
    (10*r+x)/d < 10 := by
  have e : 10*n+x = (10*r+x)+d*(10*q) := by
    rw [step,Nat.mul_add,Nat.mul_left_comm 10 d]
    omega
  rw [e,Nat.add_mul_div_left _ _ positive,
      Nat.add_mul_mod_self_left,
      Nat.add_comm _ (10*q)]
  have t := Nat.div_mul_le_self (10*r+x) d
  have b : (10*r+x)/d < 10 := by
    by_cases h : 10 ≤ (10*r+x)/d
    · have g := Nat.mul_le_mul_right d h
      omega
    · omega
  exact ⟨rfl,rfl,b⟩

/-!
## What if some are left?

*Example 15.3.* Share 7,346 pencils among six rooms. Each gets 1,224 pencils. Two pencils stay in the store.

*Proof.* Seven thousands give one each with one thousand left. That makes thirteen hundreds with the next three. Thirteen hundreds give two each with one hundred left.

Bring that hundred to the four tens. Fourteen tens give two each with two tens left. Open those and add six ones. Twenty-six ones give four each with two left.

Check $`6\times1{,}224+2=7{,}346`. The two spare pencils cannot give a whole pencil to each of six rooms.

*Lean.* sixRooms.
-/

theorem sixRooms :
    7 = 6*1+1 ∧ 13 = 6*2+1 ∧
    14 = 6*2+2 ∧ 26 = 6*4+2 ∧
    7346 / 6 = 1224 ∧ 7346 % 6 = 2 ∧
    6*1224+2 = 7346 ∧ 2 < 6 := by
  decide +kernel

/-!
*Example 15.4.* When sharing 2,184 among seven groups, begin with the first two digits together. The answer is 312.

*Proof.* Two thousands cannot give seven groups a thousand each. Turn the two thousands into twenty hundreds. With one more hundred you have 21 hundreds. Share them to get three hundreds each.

Eight tens give one ten each with one ten left. Fourteen ones give two each. Read three hundreds, one ten and two ones as 312. Check $`7\times312=2{,}184`.

*Lean.* startTogether.
-/

theorem startTogether :
    2 < 7 ∧ 10*2+1 = 21 ∧ 21 / 7 = 3 ∧
    8 = 7*1+1 ∧ 14 / 7 = 2 ∧
    2184 / 7 = 312 ∧ 7*312 = 2184 := by
  decide +kernel

/-!
*Figure 15. A zero in one share.*

Find the three tens that will not go around four rooms. Trace the arrow to the ones. How many ones can you share now?

## Exercises

*Exercise 15.1.* Share 9,045 among five groups. Where does the answer need a zero?

*Hint.* What happens to the four tens?

*Solution 15.1.* Nine thousands give one each with four left. Forty hundreds give eight each. Four tens give no whole ten to each group. Write zero tens. Forty-five ones give nine each. Check $`5\times1{,}809=9{,}045`.

*Lean.* zeroTens.
-/

theorem zeroTens :
    9 = 5*1+4 ∧ 40 = 5*8 ∧ 4 / 5 = 0 ∧
    45 = 5*9 ∧ 9045 / 5 = 1809 ∧
    5*1809 = 9045 := by
  decide +kernel

/-!
*Exercise 15.2.* Divide 4,181 by seven. Check the remainder as well as the quotient.

*Hint.* Start with 41 hundreds.

*Solution 15.2.* Give five hundreds to each group. Six hundreds remain. Share 68 tens to get nine each with five left. Now share 51 ones. Seven groups of seven use 49 of them, leaving two. Check $`7\times597+2=4{,}181` and $`2<7`.

*Lean.* sevenShares.
-/

theorem sevenShares :
    41 = 7*5+6 ∧ 68 = 7*9+5 ∧
    7*7 = 49 ∧ 51 = 7*7+2 ∧
    7*597+2 = 4181 ∧ 2 < 7 := by
  decide +kernel

/-!
*Exercise 15.3.* Jo is finding $`5{,}652\div6`. She writes a nine and a four. She stops with twelve ones. Finish the work.

*Hint.* Could the twelve make any more equal shares? Which place does the four belong in?

*Solution 15.3.* Fifty-six hundreds give nine each with two left. Twenty-five tens give four each with one left. That makes twelve ones. Give two more ones to each group. The answer is 942 with no remainder.

*Lean.* finishJo.
-/

theorem finishJo :
    56 = 6*9+2 ∧ 25 = 6*4+1 ∧ 12 = 6*2 ∧
    5652 / 6 = 942 ∧ 5652 % 6 = 0 := by
  decide +kernel

/-!
*Exercise 15.4.* A torn page shows a division by four. The answer reads $`1{,}4\square3` remainder two. A note says “share thirteen tens.” Find the missing digit and the starting number.

*Hint.* What share did each group get from those thirteen tens?

*Solution 15.4.* Thirteen tens give three tens each with one ten left. Write three in the hole. The share is 1,433. Four equal shares make 5,732. Put back the two loose ones. The starting number was 5,734. Check $`5{,}734\div4` to get 1,433 remainder two.

*Lean.* tornPage.
-/

theorem tornPage :
    13 = 4*3+1 ∧ 4*1433 = 5732 ∧
    5732+2 = 5734 ∧ 5734/4 = 1433 ∧
    5734%4 = 2 := by
  decide +kernel

end S4.Calculations

/-!
# 16. A clock with six windows
-/

namespace S4.Museum

/-!
At the Museum of Big Numbers a clock has six little windows. When the keeper presses a button, all six show zero. Then the clock counts up by one every second. There is no pause for lunch. It keeps going while the doors are shut and everyone is asleep.

Would one day be enough to reach 100,000? Make a guess on paper. Beside it write what you think the clock will show after one hour.

## Pack seconds into minutes

Use 60 seconds for one minute, 60 minutes for one hour and 24 hours for a day. In this room we measure how much time has passed, without moving the hands of a clock forward or back.

*Example 16.1.* One hour takes 3,600 seconds. A day takes 86,400 seconds.

*Proof.* Each of the 60 minutes in the hour uses 60 seconds. Six sixes make 36. Counting in tens on both sides gives $`60\times60=3{,}600`. For a day, make two piles of hours. Twenty hours take 72,000 seconds. Four more take 14,400. Put them together to get 86,400.

*Lean.* daySize.

*Example 16.2.* At the end of a day the clock is 13,600 seconds short of 100,000.

*Proof.* Count on from 86,400. Add 600 to reach 87,000. Add another 13,000 to reach 100,000. The two jumps together make 13,600 seconds. The clock needs more than one day.

*Lean.* notYet.
-/

def hour := 60 * 60
def day := 24 * hour

theorem daySize :
    6 * 6 = 36 ∧ hour = 3600 ∧
    20 * hour = 72000 ∧ 4 * hour = 14400 ∧
    day = 86400 := by decide +kernel

theorem notYet :
    day + 600 = 87000 ∧ 87000 + 13000 = 100000 ∧
    day < 100000 ∧ 100000 - day = 13600 := by
  decide +kernel

/-!
## Read the clock backward

*Example 16.3.* A reading of 7,325 seconds means two hours, two minutes and five seconds.

*Proof.* Take out two whole hours. They use 7,200 seconds. There are 125 left, too few for another hour. Take out two minutes. They use 120 seconds. The last five seconds stay loose. Read the three counts aloud with their units.

*Lean.* clockReading.

*Theorem 16.4.* For any count of seconds, take out as many complete minutes as possible. The seconds left over are fewer than 60. You can always recover the reading from those two parts.

*Proof.* Circle packets of 60 until the loose seconds cannot fill another circle. If 60 or more were left you could make another packet. The packets account for 60 times the minute count. Every other second is loose. Add the loose seconds to the packet total to recover the starting count.

*Lean.* minuteRule.
-/

theorem clockReading :
    7325 / hour = 2 ∧ 2 * hour = 7200 ∧
    7325 % hour = 125 ∧ 125 < hour ∧
    125 / 60 = 2 ∧ 2 * 60 = 120 ∧
    125 % 60 = 5 := by decide +kernel

theorem minuteRule (n : Nat) :
    n % 60 < 60 ∧ 60 * (n / 60) + n % 60 = n :=
  ⟨Nat.mod_lt _ (by decide), Nat.div_add_mod _ _⟩

/-!
*Figure 16. One reading in three parts.*

Follow the time from the clock to the packets below it. What happens to the seconds that do not fit into a whole minute?

## Exercises

*Exercise 16.1.* The clock shows 4,500 seconds. Is that a full hour and a half? Give the time in hours and minutes.

*Hint.* Begin by taking out 3,600.

*Solution 16.1.* There are 900 seconds left. Fifteen groups of 60 use 900. We have one hour and 15 minutes. A half hour would add 30 minutes, so we fall short.

*Lean.* quarterPast.

*Exercise 16.2.* A light flashes at each full minute after the start. Will it flash at 9,999 seconds? How long until its next flash?

*Hint.* Find two neighboring multiples of 60.

*Solution 16.2.* At minute 166 the count is 9,960. At minute 167 it is 10,020. The reading lies between them. Wait another 21 seconds.

*Lean.* flash.

*Exercise 16.3.* Two students read the clock. One writes 12,060 and the other writes 12,600. How many minutes apart are those readings?

*Hint.* Subtract before dividing.

*Solution 16.3.* The gap is 540 seconds. Nine groups of 60 fill it exactly. Moving the six one place changed the time by nine minutes.

*Lean.* gapInMinutes.

*Exercise 16.4.* The six windows can show up to 999,999. On the very next tick, a bell rings and all six return to zero. How many complete days have gone by when the bell rings? Give the extra hours, minutes and seconds too.

*Hint.* Find ten days first. See if there is room for an eleventh.

*Solution 16.4.* The bell marks 1,000,000 seconds. Ten days take 864,000. Eleven take 950,400. We have 49,600 seconds left. Thirteen hours take 46,800. That leaves 2,800 seconds. Take out 46 minutes, or 2,760 seconds. Keep the final 40. The bell rings after eleven days, thirteen hours, 46 minutes and 40 seconds.

*Lean.* bell.
-/

theorem quarterPast :
    4500 - hour = 900 ∧ 15 * 60 = 900 ∧
    2 * 30 = 60 ∧ 4500 < hour + 30 * 60 := by
  decide +kernel

theorem flash :
    166 * 60 = 9960 ∧ 167 * 60 = 10020 ∧
    9999 / 60 = 166 ∧ 9999 % 60 ≠ 0 ∧
    10020 - 9999 = 21 := by decide +kernel

theorem gapInMinutes :
    12600 - 12060 = 540 ∧ 9 * 60 = 540 := by
  decide +kernel

theorem bell :
    999999 + 1 = 1000000 ∧
    10 * day = 864000 ∧ 11 * day = 950400 ∧
    1000000 / day = 11 ∧ 1000000 % day = 49600 ∧
    49600 / hour = 13 ∧ 13 * hour = 46800 ∧
    49600 % hour = 2800 ∧ 2800 / 60 = 46 ∧
    46 * 60 = 2760 ∧ 2800 % 60 = 40 := by
  decide +kernel

/-!
# 17. The label printer

The museum has a drawer full of numbered labels. The printer puts one number on each label. It starts at 1, goes up by ones and never adds zeros at the front. It can print up to four digits on a label, and it stops at 9,999 even if paper is left. It prints just the digits. The commas in this book help us read the numbers.

Two wheels turn inside the printer. One counts labels. The other counts every digit the printer puts on paper. At what point will the two wheels begin to disagree?

## Keep both ends

*Example 17.1.* The labels from 98 through 102 use five pieces of paper and thirteen printed digits.

*Proof.* Lay out 98, 99, 100, 101 and 102. These are five labels. The first two need two digits each. The last three need three digits each. Four digits and nine digits make thirteen. The move from 99 to 100 is a good place to cut the line.

*Lean.* fiveLabels.

*Theorem 17.2.* On a strip of consecutive numbers, take the first number away from the last and add one. That gives the count of labels, including both ends. The last number must be at least as big as the first.

*Proof.* Put a dot on the first label. From there the difference tells you how many steps reach the last one. Each step lands on one new label. The labels you land on and the dotted label together make the whole strip. Even if you take no steps, the dotted label counts.

*Lean.* labelCount, offsetTest.
-/

theorem fiveLabels :
    [98,99,100,101,102].length = 5 ∧
    2 * 2 = 4 ∧ 3 * 3 = 9 ∧ 4 + 9 = 13 := by
  decide +kernel

def strip (a b : Nat) :=
  List.range' a (b + 1 - a)

theorem labelCount (a b : Nat) (h : a ≤ b) :
    (strip a b).length = b - a + 1 := by
  rw [strip, List.length_range']
  omega

theorem offsetTest (a b i : Nat) :
    i < (strip a b).length ↔ a + i ≤ b := by
  rw [strip, List.length_range']
  omega

/-!
## How much ink?

*Example 17.3.* A run from 1 through 1,200 prints 3,693 digits.

*Proof.* The first nine numbers use nine digits. From 10 through 99 we have 90 numbers with two digits each. That costs 180 digits. From 100 through 999 we have 900 numbers using 2,700 digits.

At 1,000 a fourth place appears. Through 1,200 we have 201 four-digit labels. They use 804 digits. Add the four bills. We get $`9+180+2{,}700+804=3{,}693`.

*Lean.* printBill.

*Example 17.4.* Counting the places separately gives the same answer.

*Proof.* Imagine four ink pads. Every one of the 1,200 labels uses the ones pad. The tens pad skips nine labels, the hundreds pad skips 99 and the thousands pad skips 999. Add the pad counts. They are 1,200, 1,191, 1,101 and 201. Together they give 3,693 again.

*Lean.* inkPads.
-/

def ink (n : Nat) :=
  n + (n - 9) + (n - 99) + (n - 999)

theorem printBill :
    99 - 10 + 1 = 90 ∧ 2 * 90 = 180 ∧
    999 - 100 + 1 = 900 ∧ 3 * 900 = 2700 ∧
    1200 - 1000 + 1 = 201 ∧ 4 * 201 = 804 ∧
    9 + 180 + 2700 + 804 = 3693 := by decide

theorem inkPads :
    1200 - 9 = 1191 ∧ 1200 - 99 = 1101 ∧
    1200 - 999 = 201 ∧ ink 1200 = 3693 := by
  decide +kernel

/-!
*Figure 17. Across the hundred mark.*

Touch one piece of paper at a time. Then touch one printed digit at a time. Say when the new place first appears.

## Exercises

*Exercise 17.1.* A tray holds labels 445 through 500. Will 55 empty spaces hold them all?

*Hint.* Mark the first label with a dot.

*Solution 17.1.* The difference is 55. With the dotted label there are 56. We need one extra space.

*Lean.* tray.

*Exercise 17.2.* The keeper needs 250 labels. The first one reads 751. What will the last one say?

*Hint.* How many steps do you need after you place the first one?

*Solution 17.2.* Take 249 steps. Add 249 to 751 to reach 1,000. Check by counting from 751 through 1,000, including both ends.

*Lean.* finalLabel.

*Exercise 17.3.* Mina says the first hundred labels need 200 digits because she can use two for each number. How far off is she?

*Hint.* Look at the first nine labels and the very last one.

*Solution 17.3.* The first nine save one digit each. The last label, 100, needs one more. Start at 200, take away nine and add one. The true count is 192, eight below Mina’s guess.

*Lean.* hundredLabels.

*Exercise 17.4.* A fresh run starts at 1. Both wheels stop after a complete label. The digit wheel reads 3,201. What is the last number on the paper? Find it without writing all the labels.

*Hint.* Use the ink bill through 999. How much of the run is still missing?

*Solution 17.4.* Through 999 we spend 2,889 digits. There are 312 more. Four digits per label give 78 new labels. Take 78 steps from 999 to get 1,077. The ink pads confirm the answer. A later label would add more digits, and stopping earlier would use too few.

*Lean.* lostWheel, onlyWheel.
-/

theorem tray :
    500 - 445 = 55 ∧
    (strip 445 500).length = 56 ∧ 55 < 56 := by
  decide +kernel

theorem finalLabel :
    250 - 1 = 249 ∧ 751 + 249 = 1000 ∧
    (strip 751 1000).length = 250 := by
  decide +kernel

theorem hundredLabels :
    200 - 9 + 1 = 192 ∧ ink 100 = 192 ∧
    200 - ink 100 = 8 := by decide

theorem lostWheel :
    ink 999 = 2889 ∧ 3201 - 2889 = 312 ∧
    78 * 4 = 312 ∧ 999 + 78 = 1077 ∧
    ink 1077 = 3201 := by decide

theorem onlyWheel (n : Nat) :
    (ink n = 3201 ↔ n = 1077) ∧
    (1077 < n → 3201 < ink n) ∧
    (n < 1077 → ink n < 3201) := by
  unfold ink
  omega

/-!
# 18. A wall of little squares

A mosaic is a picture made of little pieces. In the next gallery, each piece is a square tile. The picture shows a whale diving below a boat. The whale is dark blue. The water is pale green. Even the empty sky is made of tiles.

Jo can reach the bottom row. It has 34 tiles. Ari climbs the stairs beside the wall and counts 26 rows. How can they count the whole wall without pointing to every tile?

## Two cuts make four pieces

*Example 18.1.* A wall with 26 rows of 34 tiles contains 884 tiles.

*Proof.* Imagine drawing two lines along the cracks. One line splits the rows into 20 and six. The other line splits the columns into 30 and four.

The biggest piece has 20 rows of 30 tiles. That gives 600. To its right we have 20 rows of four, or 80. Below those two pieces sit six rows of 30 and six rows of four. They give 180 and 24. The top holds 680 altogether. The bottom holds 204. Put them together to get 884.

*Lean.* whale.

*Theorem 18.2.* Split a rectangle into two bands of rows and two bands of columns. Adding the four smaller counts gives the same total as multiplying the full row count by the full width.

*Proof.* Take one band of rows. The vertical cut sorts its tiles into a left pile and a right pile. Together those piles give the count for that whole band. Do the same in the other band. The two bands cover the whole picture. No tile crosses a cut, so no tile was counted twice.

*Lean.* fourPieces.
-/

theorem whale :
    20 * 30 = 600 ∧ 20 * 4 = 80 ∧
    6 * 30 = 180 ∧ 6 * 4 = 24 ∧
    600 + 80 = 680 ∧ 180 + 24 = 204 ∧
    680 + 204 = 884 ∧ 26 * 34 = 884 := by
  decide +kernel

theorem fourPieces (a b c d : Nat) :
    (a + b) * (c + d) =
      (a*c + a*d) + (b*c + b*d) := by
  rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]

/-!
## A check by one long strip

*Example 18.3.* A smaller wall has 19 rows of 42. We can find its 798 tiles by drawing an extra row.

*Proof.* Add a pretend strip of 42 along the bottom. Twenty rows of 42 make 840 tiles. Take the pretend strip away. Subtract 40 to get 800 and two more to get 798.

*Lean.* extraRow.

## A very expensive zero

*Example 18.4.* Ben tries to count 32 rows of 45. His note says “Two rows make 90. Three rows make 135. Add to get 225.” He missed 1,215 tiles.

*Proof.* The three in 32 means three tens of rows. Ten copies of 135 make 1,350. Keep the 90 for the last two rows. The true count is 1,440. Compare that with 225. The gap is $`1{,}440-225=1{,}215`.

*Lean.* missingTen.
-/

theorem extraRow :
    20 * 42 = 840 ∧ 840 - 40 = 800 ∧
    800 - 2 = 798 ∧ 840 - 42 = 19 * 42 ∧
    19 * 42 = 798 := by decide

theorem missingTen :
    2 * 45 = 90 ∧ 3 * 45 = 135 ∧
    90 + 135 = 225 ∧ 30 * 45 = 1350 ∧
    10 * 135 = 1350 ∧ 1350 + 90 = 1440 ∧
    32 * 45 = 1440 ∧ 1440 - 225 = 1215 := by
  decide +kernel

/-!
*Figure 18. The cuts in the whale wall.*

Cover the two lower pieces and count the top band. Now uncover the bottom band. Which little piece is easiest to miss?

## Exercises

*Exercise 18.1.* Find the number of windows in a drawing with 14 rows and 23 windows across. Try two cuts.

*Hint.* Start with ten rows of twenty.

*Solution 18.1.* The four counts are 200, 30, 80 and twelve. The top holds 230 and the bottom holds 92. The building has 322 windows.

*Lean.* windows.

*Exercise 18.2.* A tray has 31 rows of 16 stones. Would adding a row or taking one away help you find the count?

*Hint.* Look for a nearby number of whole tens.

*Solution 18.2.* Take one row off for a moment. Thirty rows hold 480. Put the sixteen stones back to get 496.

*Lean.* stones.

*Exercise 18.3.* A painter has 1,000 tiles. Can she cover a floor with 24 rows of 41 tiles? What will be left?

*Hint.* Use 40 columns and one extra column.

*Solution 18.3.* The first 40 columns use 960 tiles. The last uses 24. That makes 984. She has enough and keeps sixteen.

*Lean.* paint.

*Exercise 18.4.* A frame hides the edge of a picture. The picture has 25 rows of 36 tiles. The frame covers the top and bottom rows and the first and last tile of every row. How many tiles are hidden? Count two ways. Watch the corners.

*Hint.* First find the visible rectangle. Then count the border without putting a corner in two groups.

*Solution 18.4.* There are 900 tiles in all. The middle shows 23 rows of 34, or 782. The frame hides 118. Now start again at the edge. Two long rows cover 72. Each side needs only 23 more because both its corners already belong to the long rows. Add 46 to 72 and you get 118 again.

*Lean.* frame, borderFormula.
-/

theorem windows :
    10*20 = 200 ∧ 10*3 = 30 ∧ 4*20 = 80 ∧
    4*3 = 12 ∧ 200+30 = 230 ∧ 80+12 = 92 ∧
    230 + 92 = 322 ∧ 14 * 23 = 322 := by decide

theorem stones :
    30*16 = 480 ∧ 480+16 = 496 ∧ 31*16 = 496 := by
  decide

theorem paint :
    24*40 = 960 ∧ 960+24 = 984 ∧
    24*41 = 984 ∧ 984 ≤ 1000 ∧
    1000-984 = 16 := by decide

theorem frame :
    25*36 = 900 ∧ 25-2 = 23 ∧ 36-2 = 34 ∧
    23*34 = 782 ∧ 900-782 = 118 ∧
    2*36 = 72 ∧ 2*23 = 46 ∧ 72+46 = 118 := by
  decide

theorem borderFormula (inside wide : Nat) :
    (inside+2)*(wide+2) =
      inside*wide + (2*(wide+2) + 2*inside) := by
  rw [Nat.add_mul, Nat.mul_add inside]
  omega

/-!
# 19. The room of a billion

The next room looks empty. In the middle stands a small clear cube. On its side is a note.

“Imagine this room as a giant glass box. How many little cubes like this one would fill the box?”

Mira wants to measure all three directions of the box. Tomas wants to measure just the floor. Who will have enough information? Try it with a shoebox and a pile of blocks.

## Count one layer at a time

*Example 19.1.* A box ten cubes across, ten cubes deep and ten cubes high holds one thousand little cubes.

*Proof.* Cover the bottom with ten rows of ten. That uses a hundred cubes. You need ten layers like this one to reach the lid. Ten hundreds make a thousand.

*Lean.* firstBox.

*Theorem 19.2.* For a box with the same number of cubes across and the same number of rows in every layer, the number of layers times the count in a single layer gives the whole count.

*Proof.* Count one row. Multiply by the number of rows to cover the floor. Make one copy of that floor for each layer. Every cube has one layer and one row in that layer. Counting by layers covers each cube once. You could also count all the rows on all the layers first, then multiply by the row size.

*Lean.* layers.
-/

def boxCount (high deep across : Nat) :=
  high * (deep * across)

theorem firstBox :
    10 * 10 = 100 ∧ 10 * 100 = 1000 ∧
    boxCount 10 10 10 = 1000 := by decide

theorem layers (h d w : Nat) :
    boxCount h d w = (h*d)*w :=
  (Nat.mul_assoc h d w).symm

/-!
## A thousand millions

*Example 19.3.* A glass box one thousand cubes in each direction holds a billion little cubes. One billion is 1,000,000,000.

*Proof.* Count a thousand rows of a thousand on the floor. The first layer alone uses 1,000,000 cubes. Now stack a thousand layers. A thousand copies of one million give a billion.

Read the number in groups. The first group says one billion. The millions, thousands and ones groups each show three zeros.

*Lean.* giantBox.

When you draw the box, leave space for the layers above the floor. Would a picture of the floor alone tell someone how many layers you want?
-/

def million := 1000000
def billion := 1000000000

theorem giantBox :
    1000 * 1000 = million ∧
    1000 * million = billion ∧
    boxCount 1000 1000 1000 = billion := by
  decide +kernel

/-!
## A very slow counting game

*Example 19.4.* Imagine saying one number per second, starting with one at the end of the first second. With no breaks, you would pass 31 years of 365 days each before reaching a billion. You would finish before the end of year 32.

*Proof.* Use the museum clock’s 86,400 seconds per day. A block of 365 days takes 31,536,000 seconds. Thirty-one such blocks take 977,616,000 seconds. One more brings the count to 1,009,152,000. The billion mark sits between them.

*Lean.* longCount.

This is an imaginary game. We fixed the length of a year for the game and left out time for eating or sleeping. Try saying a few very long number names to hear why a real speaker might want a slower clock.
-/

def yearBlock := 365 * day

theorem longCount :
    yearBlock = 31536000 ∧
    31 * yearBlock = 977616000 ∧
    32 * yearBlock = 1009152000 ∧
    31 * yearBlock < billion ∧
    billion < 32 * yearBlock := by decide +kernel

/-!
*Figure 19. Stack the floor ten times.*

Trace one edge of the box. Now count the squares on the top. Imagine peeling off one layer at a time until the whole box is empty.

## Exercises

*Exercise 19.1.* Lin sees a floor of twelve rows of 25 blocks. One picture shows three layers. Another shows eight. Find both totals.

*Hint.* Make a label for one layer first.

*Solution 19.1.* A layer holds 300 blocks. Three layers hold 900. Eight hold 2,400. The floor can look just the same in both pictures.

*Lean.* sameBase.

*Exercise 19.2.* In the giant glass box, five whole layers have been lifted out. How many cubes remain?

*Hint.* Keep millions as your counting unit.

*Solution 19.2.* The box had a thousand layers. There are 995 left. Each layer holds one million. That leaves 995,000,000 cubes.

*Lean.* missingLayers.

*Exercise 19.3.* A machine counts a thousand cubes every second. How many seconds would a billion take? Have we seen this number on a clock before?

*Hint.* Find the missing factor in a thousand times what makes a billion.

*Solution 19.3.* It takes a million seconds. A thousand times a million is a billion. That is just when the six-window clock rings its bell.

*Lean.* fastMachine.

*Exercise 19.4.* A second museum wants a model of the giant box. It can fit only a hundred cubes along each edge. A guide thinks that means one tenth as many little cubes. Is that right? Compare a row, a layer and the complete box.

*Hint.* Count the missing factor again each time you add a direction.

*Solution 19.4.* The giant row holds ten model rows’ worth. A model layer has 10,000 cubes. A giant layer has a hundred times as many. The whole model holds a million cubes. A billion is a thousand times as many. The guide compared just one direction.

*Lean.* model.
-/

theorem sameBase :
    12*25 = 300 ∧ boxCount 3 12 25 = 900 ∧
    boxCount 8 12 25 = 2400 := by decide

theorem missingLayers :
    1000-5 = 995 ∧ 995*million = 995000000 ∧
    billion - 5*million = 995000000 := by decide

theorem fastMachine :
    billion / 1000 = million ∧
    billion % 1000 = 0 ∧ 999999 + 1 = million := by
  decide +kernel

theorem model :
    1000 = 10 * 100 ∧ 100*100 = 10000 ∧
    million = 100 * 10000 ∧
    boxCount 100 100 100 = million ∧
    billion = 1000 * million ∧
    billion ≠ 10 * million := by decide +kernel

/-!
# 20. Visitor number one million

The museum director has one last puzzle for you. A yellow ribbon will go to visitor number one million. The door counter adds one each time a visitor steps through. Nobody is counted twice. Staff enter through another door.

You have the counter book and a list of arriving buses. Can you work out when to get the ribbon ready? Draw a line down a sheet of paper. On the left keep a running count. On the right write how many people are still needed.

## Before the buses arrive

*Example 20.1.* Yesterday the museum closed with 998,765 visits. This morning 865 people entered. At lunch the count is 999,630. The museum still needs 370 visitors.

*Proof.* Add 800 to get 999,565. Add the remaining 65 to get 999,630. To reach a million, count on 70 to reach 999,700 and then 300 more. The two jumps are worth 370 visits.

*Lean.* morning.

*Example 20.2.* The newspaper rounds the lunch count to the nearest thousand. Its headline says “One million visits.” It is too soon to give the ribbon away.

*Proof.* The count is 630 above 999,000 and only 370 below 1,000,000. The nearer thousand is a million. The exact count is still smaller. The ribbon goes by the door counter.

*Lean.* headline.
-/

def lunch := 998765 + 865

theorem morning :
    998765 + 800 = 999565 ∧ 999565 + 65 = lunch ∧
    lunch = 999630 ∧ lunch + 70 = 999700 ∧
    999700 + 300 = million ∧
    million - lunch = 370 := by decide +kernel

theorem headline :
    lunch - 999000 = 630 ∧
    million - lunch < lunch - 999000 ∧
    ((lunch + 500) / 1000) * 1000 = million ∧
    lunch < million := by decide +kernel

/-!
## Which bus?

*Example 20.3.* Twelve buses arrive with 32 visitors each. If everyone enters, the group takes the count past a million by fourteen.

*Proof.* Ten buses bring 320 people. Two more bring 64. We have 384 in line. We needed 370. That leaves fourteen beyond the ribbon winner, and a count of 1,000,014.

*Lean.* busLine.

*Example 20.4.* The buses unload in order. Everyone from one bus enters before anyone from the next. With no other visitors, the winner is the eighteenth person from bus twelve.

*Proof.* Eleven buses bring 352 people. That brings the counter to 999,982. Eighteen places remain. The first seventeen from the last bus bring the count to 999,999. The eighteenth brings it to exactly one million. Each step through the door adds one, so no other place in that line can win.

*Lean.* winner, onlyWinner.
-/

def afterBus (n : Nat) := lunch + n * 32

theorem busLine :
    10*32 = 320 ∧ 2*32 = 64 ∧ 12*32 = 384 ∧
    384-370 = 14 ∧ afterBus 12 = million + 14 := by
  decide +kernel

theorem winner :
    11*32 = 352 ∧ afterBus 11 = 999982 ∧
    afterBus 11 + 17 = 999999 ∧
    afterBus 11 + 18 = million := by decide

theorem onlyWinner (bus place : Nat)
    (inLine : 1 ≤ place ∧ place ≤ 32) :
    (afterBus bus + place = million ↔
      bus = 11 ∧ place = 18) := by
  unfold afterBus lunch million
  omega

/-!
*Figure 20. The last bus in line.*

Follow the places from left to right across each row. Find the visitor who steps through the door just before the winner.

## Exercises

*Exercise 20.1.* The keeper prints a souvenir for everyone from the twelve buses. Each envelope holds ten souvenirs. How many envelopes are full? How many are needed in all?

*Hint.* Keep the last few souvenirs in view.

*Solution 20.1.* Divide 384 by ten. There are 38 full envelopes and four loose souvenirs. Use one more envelope. That makes 39.

*Lean.* souvenirs.

*Exercise 20.2.* A photographer wants visitor numbers 999,990 through 1,000,010 in the picture. How many people is that? Are they all on the last bus?

*Hint.* Compare the first and last numbers in the picture with the last bus’s visitor numbers.

*Solution 20.2.* There are ten people before the winner, the winner and ten after. That makes 21. Bus twelve runs from 999,983 through 1,000,014. The whole photo group fits inside that stretch.

*Lean.* photo.

*Exercise 20.3.* Change the story. Five walkers enter after bus eleven and before bus twelve. Who gets the ribbon now?

*Hint.* How many of the final eighteen places do the walkers use?

*Solution 20.3.* They use five. The count reaches 999,987. Thirteen more people bring it to a million. Now the thirteenth person from bus twelve wins.

*Lean.* walkers.

*Exercise 20.4.* Return to the original story with no walkers. Six more buses arrive after the ribbon ceremony. Each brings either 25 or 32 visitors. The final counter shows 1,000,192. How many of each kind arrived? Explain why there is only one possible answer.

*Hint.* Start all six buses with 25 people. What does changing one bus add?

*Solution 20.4.* The six buses added 178 people to 1,000,014. Six groups of 25 would give 150. The extra 28 must come in sevens. Four changes give exactly 28. So four buses carried 32 people each and two carried 25 each. Check the book. We get 128 plus 50, just the 178 we needed.

*Lean.* closingBook, lastSix.
-/

theorem souvenirs :
    384 / 10 = 38 ∧ 384 % 10 = 4 ∧
    38 * 10 < 384 ∧ 384 ≤ 39 * 10 := by decide

theorem photo :
    million - 999990 = 10 ∧
    1000010 - million = 10 ∧
    1000010 - 999990 + 1 = 21 ∧
    afterBus 11 + 1 = 999983 ∧
    afterBus 11 < 999990 ∧
    1000010 ≤ afterBus 12 := by decide

theorem walkers :
    afterBus 11 + 5 = 999987 ∧
    18-5 = 13 ∧ afterBus 11 + 5 + 13 = million := by
  decide +kernel

theorem closingBook :
    1000192 - afterBus 12 = 178 ∧ 6*25 = 150 ∧
    178-150 = 28 ∧ 32-25 = 7 ∧ 4*7 = 28 ∧
    4*32 = 128 ∧ 2*25 = 50 ∧ 128+50 = 178 := by
  decide +kernel

theorem lastSix (small large : Nat)
    (buses : small + large = 6)
    (total : afterBus 12 + small*25 + large*32 =
      1000192) :
    small = 2 ∧ large = 4 := by
  unfold afterBus lunch at total
  omega

end S4.Museum

/-!
# Reading the Lean notebook

Use this guide to compare the mathematical wording, a drawing and the statement checked by Lean. Begin with a lesson you have read together. The reference below a solution gives the name of a check. The proof map supplied with the book includes the line of the statement, all supporting declarations assigned to it and the pages on which their code begins.

## Read a concrete example

Find the name daySize in Lesson 16. It is a short calculation about a model clock. The definition hour gives a count in seconds. The definition day builds on hour. Each number in the statement has a unit supplied by the story. Lean checks the arithmetic, while a human reviewer checks that we used seconds consistently.

The symbol $`\wedge` joins facts that must all hold. A proof ending with decide may verify a whole sequence of calculations in one step. The option written as a plus sign followed by kernel requests evaluation in Lean’s kernel. A short piece of code can therefore support several steps of a child’s longer explanation.

## Watch the assumptions

The type Nat stands for the whole numbers beginning at zero. Here subtraction stops at zero. That convention is useful for the ink pads in Lesson 17. Each pad waits for its first label before charging anything. In a question asking how much is left after giving things away, there is a separate issue of whether there are enough things to give.

Find labelCount. The assumption about the first and last labels matters. Point to it before looking at the proof. Then find the name offsetTest and compare a label’s position on the strip with its printed number. The two roles can be easy to mix up when a child points to the first label and calls it step one.

The ink function models the four pads in this particular printer. A larger printer would require another term for each additional place. In the clock lesson, a year is never needed. Later, yearBlock is a deliberately fixed span of 365 days. It makes the slow counting game precise.

## Look for the general rule

In Lesson 18, compare whale with fourPieces. The first claim concerns one tiled wall. The second takes four sizes as inputs. Look for the two cuts in the products on the right of the equality. The code uses familiar distribution rules in a form the kernel checks.

In Lesson 20, onlyWinner uses a count of complete buses and a place within the next bus. Place numbers start at one and stop at 32. This is why eleven complete buses in the conclusion point to a visitor on bus twelve. Compare that interpretation with the drawing in the lesson.

The final problem has two checks. One describes a way to rebuild the closing count. The other proves that any two bus counts satisfying the story have to equal the proposed pair. A reader can ask both questions in ordinary language. Does the plan work? Could another plan work too?

## Try a change

Copy the source file before experimenting. Change a number in one of the concrete claims and ask Lean to check it. Decide which parts of the explanation would have to change as well. Then try changing a condition on a general statement. A failed proof may point to a missing assumption or simply to a need for a different argument. It is worth looking for a small example before drawing a conclusion.

# Subject index

Entries give chapter and section in reading order. In the print edition, the links give page numbers.

adding in columns · 11.1, 11.2

aligning digits · 6.1

attendance · 20.1, 20.2

billion · 19.2, 19.3

border tiles · 18.4

boxes, counting layers · 19.1

bundles of ten · 1.1, 1.2, 5.2

bundles, comparing · 6.2

bus capacity · 20.2, 20.3

carried tens · 14.2, 14.3

carrying · 11.2, 14.2

checking by addition · 12.3, 12.4

checking by multiplication · 15.1, 15.2

clock · 16.1, 16.2

column subtraction · 12.1, 12.2

comma · 4.1, 4.2

comparing numbers · 6.1, 6.2, 6.3

consecutive labels · 17.1

counter limits · 9.3, 9.4

counting a range · 17.1, 17.3

counting by hundreds · 3.1

counting by tens · 1.1, 5.4

counting digits · 17.2, 17.3

counting gaps · 7.1

cubes in layers · 19.1, 19.4

days · 16.1, 16.3

digit clues · 2.3, 4.3, 5.4

digit wheel · 17.2

digits and their values · 2.1, 2.2

digits moving left · 13.1

distributive law · 18.1

dividing by 10, 100 and 1,000 · 13.2

double rounding · 8.4

empty columns · 2.1, 2.3, 3.2

equal scores · 6.2

equal spacing · 7.1, 7.2

estimating sums · 10.1, 10.3

expanded form · 2.1, 2.3, 4.3

extra row · 18.2

extra zero at the front · 5.3, 5.4

finding the starting amount · 12.4, 15.3

first different digit · 6.1, 6.2

five digit numbers · 4.1, 4.2, 4.3

full packs · 13.2, 13.3

full thousands · 3.1, 3.3, 4.2

greater than · 6.1

grouping in threes · 4.1, 4.2

halfway test · 8.3, 9.2

hidden digits · 6.3, 10.2, 10.3

hours · 16.1

hundred mat · 1.1, 1.2

hundred thousands · 4.3, 5.1

hundreds place · 2.1, 2.2, 5.2

ink pads · 17.2

less than · 6.1

lights, flashing · 16.3

lining up digits · 11.1

lower bound · 10.2, 10.3

millions in a billion · 19.2

million · 5.1, 5.4

minutes · 16.2

missing digits · 11.3, 12.4, 14.3, 15.3

missing labels · 7.1, 7.3

mosaic · 18.1

multiplying by 10, 100 and 1,000 · 13.1

multiplying with a zero · 14.2

nearby round numbers · 14.3

nearest hundred · 8.2, 8.3

nearest ten · 8.1, 8.3

nearest thousand · 9.1

number line · 7.1, 8.1

number names · 2.1, 3.3, 4.1, 4.2, 4.3

one million seconds · 16.3, 19.4

one more than 999 · 3.2, 3.4

one more than 99 · 1.1

ones place · 2.1, 2.2

ordering cards · 6.3

overestimates · 10.3

partial products · 18.1, 18.3

peeling off digits · 5.2, 5.3

place chart · 12.2, 13.1

place value chart · 2.1, 2.2, 3.2

quotient · 13.2, 15.2

range of possible counts · 9.2, 9.3, 9.4

reading from the right · 2.1, 5.2, 5.4

rectangular arrays · 18.1, 18.4

regrouping · 11.2, 12.2, 14.2, 15.1

remainder · 13.2, 13.3, 15.2

reverse rounding · 9.2, 9.4

ribbon puzzle · 20.1, 20.2

rounding a visitor count · 20.1

rounding ties · 8.1, 8.2, 8.3, 9.2

rounding to zero · 9.3

scale model · 19.4

scale · 7.1, 7.2

seconds · 16.1, 19.3

sharing in columns · 15.1

short division · 15.1, 15.2

single-digit multiplication · 14.1, 14.2

six digit numbers · 4.1, 4.3, 5.2, 5.4

souvenir envelopes · 20.3

starting with two digits · 15.2, 15.3

step size · 7.1, 7.2, 7.3

ten strips · 1.1, 1.2

ten thousands · 4.1, 4.3, 11.2

tens place · 2.1, 2.3, 3.4

thousand envelopes · 3.1, 3.2, 3.4

thousand millions · 19.2

thousands group · 4.1, 4.2, 5.4

trading across zeros · 12.2

trading · 1.2, 1.3, 2.3, 3.2, 3.4

underestimates · 10.1

unique digits · 2.2, 5.3

units of time · 16.1, 19.3

upper bound · 10.2, 10.3

visitor numbers · 20.2, 20.3

walking backward · 7.1, 7.3

years of 365 days · 19.3

zero in the quotient · 15.1, 15.3

zeros inside numbers · 2.1, 2.3, 3.3, 4.2

-/
