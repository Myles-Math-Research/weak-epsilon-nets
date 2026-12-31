import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/- The specification is independent of the proofs. All points have real
   coordinates. A half-grid threshold is expressed without division.
   The final two questions use r² and cardinality² to avoid rounding
   real powers. -/
namespace Nets
open Finset
noncomputable section
abbrev Pt (K : Type) := K → ℝ
def project {K J : Type} [Fintype K] (A : J → K → ℕ) (x : Pt K) : Pt J :=
  fun j => ∑ k, (A j k : ℝ) * x k

def flat {K B : Type} [Fintype B] (p : Pt K) (v : B → Pt K) (w : Pt B) : Pt K :=
  fun k => p k + ∑ b, w b * v b k

def OnFlats {H B K : Type} [Fintype B] (p : H → Pt K) (v : H → B → Pt K)
    (x : Pt K) : Prop := ∃ h w, x = flat (p h) (v h) w

def Projection : Prop := ∀ (K H : Type) [Fintype K] [Fintype H] (d : ℕ), 0 < d →
    ∀ (p : H → Pt K) (v : H → Fin (d-1) → Pt K) (P : Finset (Pt K)),
    ∃ A : Fin d → K → ℕ, Set.InjOn (project A) ↑P ∧
      ∀ y : Pt (Fin d), ∀ S : Finset (Pt K),
        (∀ x ∈ S, OnFlats p v x ∧ project A x = y) → S.card ≤ d

def Hits {X : Type} (N : Finset X) (C : Set X) := ∃ x ∈ N, x ∈ C

def Transfer : Prop := ∀ (X Y H : Type) [Fintype H] (C : H → Set X) (f : X → Y) (d : ℕ),
    (∀ y : Y, ∀ S : Finset X, (∀ x ∈ S, (∃ h, x ∈ C h) ∧ f x = y) → S.card ≤ d) →
    ∀ N : Finset Y, (∀ h, Hits N (f '' C h)) →
      ∃ M : Finset X, M.card ≤ d * N.card ∧ ∀ h, Hits M (C h)

def convexR {K : Type} (C : Set (Pt K)) :=
  ∀ x ∈ C, ∀ y ∈ C, ∀ a : ℝ, 0 ≤ a → a ≤ 1 →
    (fun k => a * x k + (1 - a) * y k) ∈ C

open scoped Classical in
def Weak {K : Type} (P N : Finset (Pt K)) (r : ℝ) :=
  ∀ C : Set (Pt K), convexR C →
    (P.card : ℝ) ≤ r * (P.filter (· ∈ C)).card → Hits N C

def Hard (d : ℕ) (r t : ℝ) : Prop :=
  ∃ P : Finset (Pt (Fin d)), P.Nonempty ∧ ∀ N, Weak P N r → t ≤ (N.card : ℝ)

def dim (s : ℕ) := (s+1)*(s+2)/2

def Target : Prop := ∀ s : ℕ, 1 ≤ s → ∃ c : ℝ, 0 < c ∧ ∃ r₀ : ℝ, 1 ≤ r₀ ∧
  ∀ r : ℝ, r₀ ≤ r → ∃ P : Finset (Pt (Fin (dim s))), P.Nonempty ∧
    ∀ N, Weak P N r → c * r^(s+2) ≤ (N.card : ℝ)^2

def Six : Prop := ∃ c : ℝ, 0 < c ∧ ∃ r₀ : ℝ, 1 ≤ r₀ ∧
    ∀ r : ℝ, r₀ ≤ r → Hard 6 r (c*r^2)
end
end Nets
