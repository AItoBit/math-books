"""Text descriptions for reflowable figures and optional practice mode on the web."""
import re

ART=[
    'Ten separate strips of ten squares match the ten rows of a square mat containing 100 squares.',
    'A place chart shows four hundred mats, no ten strips and six loose squares. Its digits read 406.',
    'One more picture changes 999 to 1,000. Three trades change ten ones to a ten, ten tens to a hundred and ten hundreds to a thousand.',
    'The scoreboard groups 302,045 into 302 thousands and 045 in the last group. Its value is 302,000 plus 45.',
    'The seven digits of 1,000,000 form three groups. Ten trucks below stand for ten loads of 100,000 beads each.',
    'The Foxes have 64,892 points and the Owls have 65,013. Both scores start with six. The thousands digits, four and five, are highlighted.',
    'Five evenly spaced trail marks read 1,200, 1,350, 1,500, 1,650 and 1,800. Each of four jumps adds 150.',
    'On the tens line, 325 is halfway from 320 to 330 and rounds up to 330. On the hundreds line, 325 is below the halfway point of 350 and rounds to 300.',
    'Counts from 23,500 through 24,499 round to 24,000. One below the range rounds to 23,000. One above it rounds to 25,000.',
    'Two ticket counts begin with 32 and 26. Their ones digits are hidden. The smallest total is 320 plus 260, or 580. The largest is 329 plus 269, or 598.',
    'The written addition 3,786 plus 647 gives 4,433. Arrows lead left to a carried one above the tens, hundreds and thousands.',
    'A place chart trades 5 thousands and 2 ones into 4 thousands, 9 hundreds, 9 tens and 12 ones. Each row opens one group.',
    'The number 407 becomes 4,070, then 40,700, then 407,000. Colored digits move one column left each time as zeros fill the open places.',
    'Six groups of 2,478 make 14,868. In the tens column, six times seven plus four carried tens gives 46 tens. Write 6 tens and carry 4 hundreds.',
    'Short division of 6,432 by 4 gives 1,608. The four amounts shared from left to right are 6 thousands, 24 hundreds, 3 tens and 32 ones.',
    'A clock showing 007325 seconds is split into 7,200 seconds, 120 seconds and 5 seconds. These represent two hours, two minutes and five seconds.',
    'Five labels show 98, 99, 100, 101 and 102. The first pair uses two digits each and the last three use three each.',
    'A 26 by 34 tile picture is split after 20 rows and 30 columns. The four regions contain 600, 80, 180 and 24 tiles.',
    'A cube with ten small cubes along each edge. The top layer is shaded to show its ten rows of ten.',
    'The last bus has 32 places. Place 17 reaches 999,999, place 18 wins the ribbon, and fourteen later arrivals follow.',
]

def practice(page):
    pattern=(r'<p><strong>Hint\.</strong>\s*(.*?)'
             r'<p><strong>Solution (\d+\.\d+)\.</strong>\s*(.*?)'
             r'(<p><a href="#proof-\d+">Check .*?</a></p>)')
    def fold(m):
        return ('<details class="hint"><summary>Show a hint</summary><p>'
                +m[1]+'</details>\n<details class="answer"><summary>Solution '
                +m[2]+'</summary><p>'+m[3]+m[4]+'</details>')
    page,n=re.subn(pattern,fold,page,flags=re.S)
    if n!=80:
        raise ValueError(f'Expected 80 solutions, found {n}')
    return page
