import Std
set_option doc.verso true
set_option doc.verso.suggestions false
set_option warningAsError true
/-!
# Typed Terms and Substitution

F7 · Type Theory · AItoBit Mathematics Series · 2026 working edition

This original English study edition follows selected ideas from Duc-Tam Nguyen, *Math 3.0, Volume F7: Type Theory*, version 0.1.93. The explanations and examples in this edition have been rewritten and the scope is recorded below. The reference text and this adaptation are distributed under [CC BY-NC-SA 4.0](https://creativecommons.org/licenses/by-nc-sa/4.0/).

The edition text is CC BY-NC-SA 4.0. Repository code is distributed under GPL-3.0; imported libraries retain their own licenses.

The executable listings use Lean 4.36.0 and the repository's pinned Mathlib. Read the mathematical statements first, then inspect their types and proofs. Imported results retain their original hypotheses. The edition is a working study text with selected formal results.
-/

namespace EditionF7
/-!
## 1. Types and variables

The language has a base type and function types. A context is a list of types. A variable carries evidence that a type occurs at a position in the context. The here constructor refers to the newest variable, while there moves past one binder. Terms are indexed by their context and type, so ill-typed applications cannot be constructed.
-/
inductive Ty where
  | base
  | arr : Ty → Ty → Ty
  deriving DecidableEq
inductive Var : List Ty → Ty → Type where
  | here {Γ A} : Var (A :: Γ) A
  | there {Γ A B} : Var Γ A → Var (B :: Γ) A
inductive Term : List Ty → Ty → Type where
  | var {Γ A} : Var Γ A → Term Γ A
  | app {Γ A B} : Term Γ (.arr A B) → Term Γ A → Term Γ B
  | lam {Γ A B} : Term (A :: Γ) B → Term Γ (.arr A B)
/-!
## 2. Renaming under a binder

A renaming maps variables in one context to variables of the same type in another. Under a lambda, the new bound variable maps to itself and older variables follow the original renaming. This lifting rule avoids capturing the new variable. Structural recursion then renames an entire term.
-/
abbrev Ren (Γ Δ : List Ty) := ∀ {A}, Var Γ A → Var Δ A
def liftRen {Γ Δ : List Ty} (r : Ren Γ Δ) (B : Ty) : Ren (B :: Γ) (B :: Δ)
  | _, .here => .here
  | _, .there v => .there (r v)
def rename {Γ Δ : List Ty} (r : Ren Γ Δ) : {A : Ty} → Term Γ A → Term Δ A
  | _, .var v => .var (r v)
  | _, .app f x => .app (rename r f) (rename r x)
  | _, .lam t => .lam (rename (liftRen r _) t)
/-!
## 3. Substitution

A substitution replaces each variable with a term of its type. Under a binder, preserve the new variable and weaken the replacement terms into the extended context. The single substitution removes one assumption by supplying an argument. Applying it to the body of the identity returns that argument by computation.
-/
abbrev Sub (Γ Δ : List Ty) := ∀ {A}, Var Γ A → Term Δ A
def liftSub {Γ Δ : List Ty} (s : Sub Γ Δ) (B : Ty) : Sub (B :: Γ) (B :: Δ)
  | _, .here => .var .here
  | _, .there v => rename (fun w => .there w) (s v)
def substTerm {Γ Δ : List Ty} (s : Sub Γ Δ) : {A : Ty} → Term Γ A → Term Δ A
  | _, .var v => s v
  | _, .app f x => .app (substTerm s f) (substTerm s x)
  | _, .lam t => .lam (substTerm (liftSub s _) t)
def identity (A : Ty) : Term [] (.arr A A) := .lam (.var .here)
def singleSub {Γ : List Ty} {A : Ty} (arg : Term Γ A) : Sub (A :: Γ) Γ
  | _, .here => arg
  | _, .there w => .var w
def betaBody {Γ : List Ty} {A B : Ty} (body : Term (A :: Γ) B)
    (arg : Term Γ A) : Term Γ B :=
  substTerm (singleSub arg) body
theorem identity_application {Γ : List Ty} {A : Ty} (t : Term Γ A) :
    betaBody (.var .here) t = t := rfl
/-!
## 4. Interpreting terms

Interpret the base type as natural numbers and function types as Lean functions. An environment gives a meaning to each variable. An abstraction extends the environment when it receives an argument. The renaming theorem states that changing variable names leaves meanings unchanged when the environments agree.
-/
def Meaning : Ty → Type
  | .base => Nat
  | .arr A B => Meaning A → Meaning B
abbrev Env (Γ : List Ty) := ∀ {A}, Var Γ A → Meaning A
def extendEnv {Γ : List Ty} {A : Ty} (e : Env Γ) (a : Meaning A) : Env (A :: Γ)
  | _, .here => a
  | _, .there v => e v
def interpret {Γ : List Ty} (e : Env Γ) : {A : Ty} → Term Γ A → Meaning A
  | _, .var v => e v
  | _, .app f x => interpret e f (interpret e x)
  | _, .lam t => fun a => interpret (extendEnv e a) t
theorem interpret_identity (A : Ty) (a : Meaning A) :
    interpret (Γ := []) (fun v => nomatch v) (identity A) a = a := rfl
theorem interpret_rename {Γ Δ : List Ty} (r : Ren Γ Δ) {A : Ty}
    (t : Term Γ A) (e : Env Γ) (d : Env Δ)
    (h : ∀ {B} (v : Var Γ B), d (r v) = e v) :
    interpret d (rename r t) = interpret e t := by
  induction t generalizing Δ with
  | var v => exact h v
  | app f x ihf ihx =>
    simp only [rename, interpret]
    rw [ihf r e d h, ihx r e d h]
  | lam t ih =>
    funext a
    apply ih
    intro B v
    cases v with
    | here => rfl
    | there v => exact h v
/-!
## 5. Substitution and meaning

Interpretation commutes with substitution when the target environment evaluates every replacement to its source value. The lambda case uses the renaming theorem for weakened replacement terms. This establishes semantic correctness for the simply typed calculus. Strong normalization and polymorphic or dependent calculi require additional arguments.
-/
theorem interpret_subst {Γ Δ : List Ty} (s : Sub Γ Δ) {A : Ty}
    (t : Term Γ A) (e : Env Γ) (d : Env Δ)
    (h : ∀ {B} (v : Var Γ B), interpret d (s v) = e v) :
    interpret d (substTerm s t) = interpret e t := by
  induction t generalizing Δ with
  | var v => exact h v
  | app f x ihf ihx =>
    simp only [substTerm, interpret]
    rw [ihf s e d h, ihx s e d h]
  | lam t ih =>
    funext a
    apply ih
    intro B v
    cases v with
    | here => rfl
    | there v =>
      change interpret (extendEnv d a) (rename (fun w => .there w) (s v)) = e v
      exact (interpret_rename (fun w => .there w) (s v) d (extendEnv d a)
        (fun _ => rfl)).trans (h v)
/-!
## 6. Beta reduction and compositional meaning

A beta redex applies a lambda abstraction to an argument. Its contractum replaces the bound variable in the body with that argument. To compare their meanings, let the original environment interpret the argument to a value a. Interpretation of the application evaluates the body in the environment extended by a. The substitution theorem yields the same value for the contractum. Its pointwise hypothesis is verified by inspecting a variable. The newest variable becomes the argument, while each older variable keeps its former interpretation.

Reduction can also take place inside an application or underneath a lambda. Under a lambda, compare the two functions at an arbitrary argument. Under an application, replace the meaning of the changed operand using the induction hypothesis. Chaining steps preserves meaning by transitivity.
-/
theorem beta_sound {Γ : List Ty} {A B : Ty} (body : Term (A :: Γ) B)
    (arg : Term Γ A) (env : Env Γ) :
    interpret env (.app (.lam body) arg) = interpret env (betaBody body arg) := by
  change interpret (extendEnv env (interpret env arg)) body =
    interpret env (substTerm (singleSub arg) body)
  symm
  apply interpret_subst
  intro T v
  cases v with
  | here => rfl
  | there v => rfl

inductive Step : {Γ : List Ty} → {A : Ty} → Term Γ A → Term Γ A → Prop where
  | beta {Γ A B} (b : Term (A :: Γ) B) (a : Term Γ A) :
      Step (.app (.lam b) a) (betaBody b a)
  | left {Γ A B} {f g : Term Γ (.arr A B)} (a : Term Γ A) :
      Step f g → Step (.app f a) (.app g a)
  | right {Γ A B} (f : Term Γ (.arr A B)) {a b : Term Γ A} :
      Step a b → Step (.app f a) (.app f b)
  | under {Γ A B} {s t : Term (A :: Γ) B} :
      Step s t → Step (.lam s) (.lam t)

theorem step_sound {Γ : List Ty} {A : Ty} {s t : Term Γ A}
    (h : Step s t) (env : Env Γ) : interpret env s = interpret env t := by
  induction h with
  | beta b a => exact beta_sound b a env
  | left a _ ih => exact congrFun (ih env) (interpret env a)
  | right f _ ih => exact congrArg (interpret env f) (ih env)
  | under _ ih => exact funext (fun a => ih (extendEnv env a))

inductive Steps {Γ : List Ty} {A : Ty} : Term Γ A → Term Γ A → Prop where
  | refl (a : Term Γ A) : Steps a a
  | cons {a b c : Term Γ A} : Step a b → Steps b c → Steps a c

theorem steps_sound {Γ : List Ty} {A : Ty} {s t : Term Γ A}
    (h : Steps s t) (env : Env Γ) : interpret env s = interpret env t := by
  induction h with
  | refl _ => rfl
  | cons h _ ih => exact (step_sound h env).trans ih

/-!
**Exercise 6.1.** Exhibit a one-step reduction of the identity applied to any well-typed argument. The body of the identity is the newest variable. Substituting for it gives the argument itself.
-/
theorem identity_reduces {Γ : List Ty} {A : Ty} (a : Term Γ A) :
    Step (.app (.lam (.var .here)) a) a :=
  Step.beta (.var .here) a

end EditionF7

/-!
## Scope and further study

The formal language is simply typed lambda calculus. Strong normalization, System F, dependent types and the metatheory of Lean are not formalized here.

For the reference text, see the attached Math 3.0 volume identified on the title page. The Lean source is the authoritative checked text for this edition.
-/
