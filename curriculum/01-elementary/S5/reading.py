"""Text descriptions for reflowable figures and optional practice mode on the web."""
import re

ART=[
    'Two strips of twelve squares. The first has a crease between two groups of six. The second has five squares on one side of the crease and seven on the other.',
    'A strip of fifteen squares has five panels of three squares each. One gold panel is one fifth of the strip.',
    'Blue tiles occupy places one, three and five in the first row and places one, two and three in the next. Each row has three blue tiles out of five.',
    'A number line from zero to one has four equal hops of two squares each. An ant lands at three fourths, six squares from zero.',
    'Seven thirds of a tail are grouped into two full sets of three pieces and one extra third. The label reads seven thirds equals two and one third.',
    'Three equal strips show two thirds, four sixths and six ninths in blue. A dotted line marks where all three blue lengths end.',
    'Each border has eight orange tiles and four cream tiles. Frames around single tiles, pairs and groups of four show eight twelfths, four sixths and two thirds.',
    'Equal ribbons show three eighths shorter than five eighths. Another pair shows three eighths shorter than three fourths.',
    'The halfway flag is between three sevenths and four sevenths. Two copies of three sevenths fall one piece short of a whole. Two copies of four sevenths go one piece past it.',
    'Two grids each have three columns and four rows. Two blue columns cover eight of twelve boxes. Three green rows cover nine of twelve boxes.',
    'Three strips have eight equal spaces each. Three red eighths and two blue eighths join at a gold pin to make five eighths on the last strip.',
    'A panel with three rows of four squares has seven green squares and five empty ones. The labels read seven twelfths covered and five twelfths bare.',
    'On three equal grids of six squares, a yellow row covers one half, a blue column covers one third, and the two colors together cover five sixths.',
    'A ruler counts twelfths of a yard. A ribbon reaches mark ten. Scissors at mark three cut off a quarter of a yard, leaving seven twelfths.',
    'Three whole strips and one fifth become two wholes and six fifths. Red lines cross out one whole and four fifths, leaving one whole and two fifths.',
    'Five cups hold four bows each. The first three cups are green and the last two are blue.',
    'Five columns cross four rows. Three columns are blue. Two rows are striped. Six panes have both marks.',
    'A yard has eight equal boxes. One loop fills the first three. Two more boxes hold gold ribbon and the sixth box needed for the second loop is empty.',
    'A grid has five columns of four pieces. The first three columns each supply one piece to each table A through D. The other two columns are blank.',
    'Three rows of eight tails. Two teal quarter yards start every tail. The first eight tails each take an extra gold quarter yard.',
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
