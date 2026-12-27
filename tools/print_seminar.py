"""Print features specific to the algebraic topology seminar."""

from figures import RUST, TEAL
from seminar_figures import diagram, NOTES
from year4 import SEMESTER


# Print beside the argument that uses the drawing, even when chapter lengths change.
PLATES = ("Definition. A retraction", "Lemma. Suppose p₀", "Example. Identify the three",
          "Lemma. Taking coboundary", "Theorem. On any set")
TOPICS = [
    ("Basepoint change", "basepoint_change_homotopic"),
    ("Boundary of the triangle", "parachute_boundary_injective"),
    ("Chain homotopy", "cycle_difference"),
    ("Cochains and evaluation", "cocycle_test"),
    ("Commuting products", "two_products"),
    ("Contractibility", "contractible_iff_outgoing_null"),
    ("Duality and exactness", "zmod_four_dual_not_exact"),
    ("Exact sequences", "exact_five_middle_zero"),
    ("Homotopy equivalence", "replaceByHomotopic"),
    ("Induced multiplication", "induced_mul"),
    ("Interchange of axes", "interchange"),
    ("Normal form", "unique_normal_form"),
    ("Path cancellation", "path_cancel_right"),
    ("Path components", "pathComponents"),
    ("Potentials", "potential_unique"),
    ("Pullbacks", "pullback_coboundary"),
    ("Retracts", "retract_contractible"),
    ("Simple connectedness", "simply_connected_of_based_loops"),
    ("Singular homology", "singular_retract_split"),
    ("Splittings", "splitting"),
]


def seminar_edition(base, flow, left, right, muted):
    class Seminar(base):
        def contents(self):
            super().contents()
            self.practice = []
            self.drawn = set()

        def page(self, heading="", n=0):
            super().page(heading, n)
            if self.p > 1:
                self.put(left + 144, 33, "Topics and problems", "SansB", 10, TEAL)
                self.c.linkRect("", "topics", (left+141, 24, left+240, 50), thickness=0)
            if n:
                self.c.bookmarkPage(f"p{self.p}")

        def prose(self, v):
            if self.n and v.startswith(PLATES[self.n-1]):
                lines = flow(NOTES[self.n-1], right-left-20, "Sans", 10.5)
                height = 153 + len(lines)*14
                self.need(height + len(flow(v, right-left))*17 + 40)
                self.c.saveState()
                self.c.translate(left+90, self.y-123)
                self.c.scale(.62, .62)
                diagram(self.c, self.n, SEMESTER / "figures" / f"TopologySeminar-{self.n}.svg")
                self.c.restoreState()
                self.drawn.add(self.n)
                for i, line in enumerate(lines):
                    self.put(left+10, self.y-139-14*i, line, "Sans", 10.5, muted)
                self.y -= height
            if v.startswith(("Exercise.", "Workshop.")):
                self.need(17*len(flow(v, right-left)) + 85)
                key = "task" + str(len(self.practice)+1)
                self.c.bookmarkPage(key, fit="FitH", top=self.y+18)
                self.practice.append((self.n, v.split(".")[0], self.p, key))
            if v.startswith(("Theorem.", "Definition.", "Example.", "Lemma.")):
                self.need(17*len(flow(v, right-left))+50)
            if v.startswith(("Reading note.", "Notation.", "Prerequisites.")):
                self.need(17*len(flow(v, right-left))+12)
            super().prose(v)

        def verification(self):
            assert self.drawn == set(range(1, 6))
            self.n = 0
            super().verification()
            self.page("Study index")
            self.anchor("topics", "Topics and problems")
            self.title_line("Find an argument")
            self.prose("Each topic opens its Lean declaration. For practice, use the lower table to return to a question and work through its hint and solution.")
            pages = {name: p for _, _, name, p in self.index}
            for i, (term, name) in enumerate(TOPICS):
                p = pages[name]
                x = left + (i // 10)*245
                y = self.y - (i % 10)*21
                self.put(x, y, term, "Sans", 11.6)
                self.put(x+218, y, str(p), "SansB", 11.6, TEAL, True)
                self.c.linkRect("", f"p{p}", (x, y-4, x+220, y+12), thickness=0)
            self.y -= 226
            self.bar(self.y)
            self.y -= 37
            self.title_line("Exercises and workshops")
            for n in range(1, 6):
                self.put(left, self.y, f"Chapter {n}", "SansB", 11, TEAL)
                x = left+82
                number = 0
                for chapter, role, p, key in self.practice:
                    if n == chapter:
                        if role == "Exercise":
                            number += 1
                            role = f"Ex. {chapter}.{number}"
                        label = f"{role}  ·  {p}"
                        self.put(x, self.y, label, "Sans", 10.8, RUST)
                        self.c.linkRect("", key, (x, self.y-5, x+83, self.y+12), thickness=0)
                        x += 94
                self.y -= 25
            self.prose("To check your proof, name the two objects being compared and say which relation connects them. For a quotient, explain why replacing a representative leaves the answer unchanged.")

    return Seminar
