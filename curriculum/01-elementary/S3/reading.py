"""Text descriptions for reflowable figures and optional practice mode on the web."""
import re

ART=[
    'Three plates in a row, each with four berries.',
    'A rabbit takes four equal jumps from zero. The landings are 3, 6, 9 and 12.',
    'A window with three rows of five panes turns into five rows of three panes. The marked column becomes a row.',
    'Compare four empty baskets, a basket of four lemons and four baskets with one lemon each.',
    'Six hands show five fingers each. Three loops group them in pairs.',
    'Six rows of seven stamps are split into two rectangles with three rows each.',
    'One strip of three fish is copied to give two strips, then four and then eight.',
    'The tray has ten rows of seven plums. A strip covers one whole row.',
    'A spot covers the product in row six, column seven. The box above reads 35 and the box to the left reads 36.',
    'Ten blue groups of three and four green groups of three become four tens and two ones.',
    'Three plates each hold five muffins. The wrapper colors show which muffins were shared in the same round.',
    'Five jumps of four take the flag count from twenty to zero. Each jump marks a bundle.',
    'Four rows of six apples turn into six rows of four. Both trays hold 24.',
    'Three bags contain five shells each. Two more shells lie outside.',
    'Each of five rows has five seats. The first four rows are full. Three of the final five seats have riders.',
    'Each of four mats holds a bundle marked ten and eight individual paper strips.',
    'A six-square strip is compared with a nine-square strip and three copies of the six-square strip laid end to end.',
    'A three-row table pairs the moon, fish and leaf stamps with round and square cards.',
    'The same twenty-four tiles make four rows of six or three rows of eight. Red edge markers count 20 and 22.',
    'Seven rows of eight seats have 51 visitors, four lighting crew members and one seat with a question mark.'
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
