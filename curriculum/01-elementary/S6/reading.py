"""Text descriptions for reflowable figures and optional practice mode on the web."""
import re

ART=[
    'A tray has ten equal pockets, with seedlings in the first three. The label reads 0.3 tray, three tenths.',
    'Two garden maps each have ten rows of ten squares. Six yellow squares are labeled 0.06. Six full blue rows are labeled 0.60.',
    'A straight root stretches from zero to fourteen millimeters on a ruler. Its length is 0.014 meter.',
    'Three pots stand at 0.53, 0.58 and 0.60 meter on a number line from 0.50 to 0.60 with ten equal steps.',
    'A dot at 0.95 is five hundredths from both 0.9 and 1.0. A marker highlights 1.0 as the higher choice.',
    'A jug has a first pour of 1.80 liters and a second pour of 0.47 liter. The sum beside it aligns both decimal points and gives 2.27 liters.',
    'A bee takes two jumps of 0.02 along a number line from 3.98 through 4.00 to 4.02. The full gap is 0.04.',
    'The place chart shows 0.036, 0.36, 3.6 and 36 liters for one, ten, a hundred and a thousand pots. The three and the six shift left at each step.',
    'On a ten by ten mat, three rows of four green squares mark a tray measuring 0.3 meter by 0.4 meter. The tray covers 0.12 square meter.',
    'Eighteen boxes each stand for a tenth of a liter. Six frames each contain three boxes, showing six scoops of 0.3 liter in 1.8 liters.',
    'In a tray with ten rows of ten cups, green sprouts fill three rows and seven more cups. The count is thirty-seven out of a hundred, or thirty-seven percent.',
    'A peg at the seventy-fifth mark on a string of one hundred spaces carries three labels. They read three quarters, zero point seven five and seventy-five percent.',
    'Ten piles of six bulbs have three green piles and half a gold pile. Eighteen green bulbs and three gold bulbs make twenty-one of sixty, or thirty-five percent.',
    'Three shelves hold eight pots each. Green pots on two shelves meet the goal of sixteen pots. Gold pots on the last shelf bring the total to twenty-four pots, or one hundred fifty percent of the goal.',
    'Three of five equal boxes hold eighteen pots, or sixty percent. Each box holds six, so the five boxes together hold thirty pots.',
    'Each row adds five plants. One extra group of five is a quarter of twenty but an eighth of forty.',
    'Two price calculations start at 235 cents. Rounding the discount gives a price of 211 cents. Rounding the amount due gives 212 cents.',
    'Three water levels read 10, 12 and 9.6 liters. A dashed line at 10 liters runs just above the final water level.',
    'Eight dots in the first ten cells and five dots in each of the next nine rows give 53 sprouts from 100 seeds.',
    'Five rows in sun each have nine sprouts and one bare seed. Three rows in shade each have seven sprouts and three bare seeds.',
]

def practice(page):
    pattern=(r'<p><strong>Hint\.</strong>\s*(.*?)'
             r'<p><strong>Solution (\d+\.\d+)\.</strong>\s*(.*?)'
             r'(<p><a href="#check-\d+">Check .*?</a></p>)')
    def fold(m):
        return ('<details class="hint"><summary>Show a hint</summary><p>'
                +m[1]+'</details>\n<details class="answer"><summary>Solution '
                +m[2]+'</summary><p>'+m[3]+m[4]+'</details>')
    page,n=re.subn(pattern,fold,page,flags=re.S)
    if n!=80:
        raise ValueError(f'Expected 80 solutions, found {n}')
    return page
