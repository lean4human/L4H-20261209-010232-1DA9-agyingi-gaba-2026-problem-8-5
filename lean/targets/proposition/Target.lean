import Mathlib.Basic.NNReal.Basic
import Mathlib.Order.GaloisConnection.Basic

universe u

open scoped NNReal

/-- A family of double balls is represented by the set of its center and radii triples. -/
def AgyingiGaba85.QHyperconvex {L : Type u} (d : L → L → ℝ≥0) : Prop :=
  ∀ S : Set (L × ℝ≥0 × ℝ≥0),
    (∀ p ∈ S, ∀ q ∈ S, d p.1 q.1 ≤ p.2.1 + q.2.2) →
    ∃ z : L, ∀ p ∈ S, d p.1 z ≤ p.2.1 ∧ d z p.1 ≤ p.2.2

/-- A compatible distance on the carrier realizes the lattice up to isomorphism. -/
def AgyingiGaba85.Realizable (L : Type u) [CompleteLattice L] : Prop :=
  ∃ d : L → L → ℝ≥0, ∃ D : ℝ≥0,
    (∀ x y, d x y ≤ D) ∧
    (∀ x y z, d x z ≤ d x y + d y z) ∧
    (∀ x y, d x y = 0 ↔ x ≤ y) ∧
    AgyingiGaba85.QHyperconvex d

/-- A bounded additive family of left adjoints with the right limit law. -/
def AgyingiGaba85.HasAction (L : Type u) [CompleteLattice L] : Prop :=
  ∃ F : ℝ≥0 → L → L, ∃ D : ℝ≥0,
    (∀ x, F 0 x = x) ∧
    (∀ x, F D x = ⊥) ∧
    (∀ r s x, F (r + s) x = F r (F s x)) ∧
    (∀ r, ∃ G : L → L, GaloisConnection (F r) G) ∧
    (∀ r x, F r x = sSup ((fun t => F t x) '' Set.Ioi r))

def wishpool_target_prop : Prop :=
  ∀ (L : Type u) (_ : CompleteLattice L),
    AgyingiGaba85.Realizable L ↔ AgyingiGaba85.HasAction L
