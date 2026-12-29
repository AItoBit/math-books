import C31
import C31Lab.Formalization
import C31Lab.Certificate

set_option warningAsError true

open C31.Formalization

example : 2*payment toy 4 ≤ budget toy 4 := toy_valid.mean

open C31.Certificate

example (v : List Row) (a b : Int)
    (h : Fits 3 2 a b (gram v)) : 8*b ≤ (gram v).xx :=
  three_halves v a b h
