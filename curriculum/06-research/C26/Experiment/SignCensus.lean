import Std

set_option warningAsError true

namespace C26.SignCensus

/-! A finite census for Chapter 58. Each sign string is retained,
including its global negative. The formula evaluates I + u uᵀ directly
for u = (3, 2, 1, 0). All arithmetic is integral. -/

abbrev Signs := (Bool × Bool) × (Bool × Bool)

def sign (b : Bool) : Int := if b then -1 else 1

def strings : List Signs :=
  [false, true].flatMap fun a =>
  [false, true].flatMap fun b =>
  [false, true].flatMap fun c =>
  [false, true].map fun d => ((a,b),(c,d))

def reading (z : Signs) : Int :=
  let a := sign z.1.1
  let b := sign z.1.2
  let c := sign z.2.1
  let d := sign z.2.2
  a^2 + b^2 + c^2 + d^2 + (3*a + 2*b + c)^2

def axisReading (z : Signs) : Int :=
  10 + (sign z.1.2)^2 + (sign z.2.1)^2 + 1 +
    (2 * sign z.1.2 + sign z.2.1)^2

def alignedReading (z : Signs) : Int :=
  (sign z.1.1)^2 + (sign z.1.2)^2 + (sign z.2.1)^2 +
    (sign z.2.2)^2 + 14*(sign z.1.1)^2

theorem enumeration : strings.length = 16 ∧ strings.Nodup := by decide

theorem histogram :
    let xs := strings.map reading
    xs.count 40 = 4 ∧ xs.count 20 = 4 ∧
    xs.count 8 = 4 ∧ xs.count 4 = 4 ∧
    xs.all (fun x => [40,20,8,4].contains x) = true := by decide

theorem moments :
    (strings.map reading).sum = 16*18 ∧
    (strings.map (fun z => (reading z - 18)^2)).sum = 16*196 := by decide

theorem deflated :
    (strings.map axisReading).count 14 = 8 ∧
    (strings.map axisReading).count 22 = 8 ∧
    (strings.map (fun z => (axisReading z - 18)^2)).sum = 16*16 := by decide

theorem aligned :
    (strings.map alignedReading).count 18 = 16 ∧
    (strings.map (fun z => (alignedReading z - 18)^2)).sum = 0 := by decide

#print axioms enumeration
#print axioms histogram
#print axioms moments
#print axioms deflated
#print axioms aligned

end C26.SignCensus
