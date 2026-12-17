import Mathlib.Data.Fin.Rev
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Choose.Basic

inductive WirdanePattern where
  | p312
  | p213
  | p132
  | p231

def wirdaneOccurs {n : ℕ} (τ : WirdanePattern) (a b c : Fin n) : Prop :=
  match τ with
  | .p312 => b < c ∧ c < a
  | .p213 => b < a ∧ a < c
  | .p132 => a < c ∧ c < b
  | .p231 => c < a ∧ a < b

/-- The bound counts positions before the chosen extremum from the side in Definition 3.1. -/
def wirdaneReferenceWithin {n : ℕ} (τ : WirdanePattern) (k : ℕ)
    (π : Equiv.Perm (Fin n)) : Prop :=
  match τ with
  | .p312 => ∀ i : Fin n, (π i).val + 1 = n → i.val ≤ k
  | .p213 => ∀ i : Fin n, (π i).val + 1 = n → n - 1 - i.val ≤ k
  | .p132 => ∀ i : Fin n, (π i).val = 0 → i.val ≤ k
  | .p231 => ∀ i : Fin n, (π i).val = 0 → n - 1 - i.val ≤ k

def wirdaneCumulativeFamily (τ : WirdanePattern) (n k : ℕ) : Set (Equiv.Perm (Fin n)) :=
  fun π =>
    (∀ i j l : Fin n, i < j → j < l → ¬ wirdaneOccurs τ (π i) (π j) (π l)) ∧
      wirdaneReferenceWithin τ k π

noncomputable def wirdaneInv {n : ℕ} (π : Equiv.Perm (Fin n)) : ℕ :=
  (Finset.univ.filter fun ij : Fin n × Fin n => ij.1 < ij.2 ∧ π ij.2 < π ij.1).card

noncomputable def wirdaneSelectedStatistic {n : ℕ} (τ : WirdanePattern)
    (π : Equiv.Perm (Fin n)) : ℕ :=
  match τ with
  | .p312 | .p231 => wirdaneInv π
  | .p213 | .p132 => n.choose 2 - wirdaneInv π

/-- The identity, position reversal, value complement, and reverse-complement. -/
def wirdaneSymmetry {n : ℕ} (τ : WirdanePattern) (π : Equiv.Perm (Fin n)) :
    Equiv.Perm (Fin n) :=
  match τ with
  | .p312 => π
  | .p213 => Fin.revPerm.trans π
  | .p132 => π.trans Fin.revPerm
  | .p231 => (Fin.revPerm.trans π).trans Fin.revPerm

/-- The explicit statistic-preserving bijections asked for in Section 9, item (2). -/
def wishpool_target_prop : Prop :=
  ∀ n k : ℕ, 1 ≤ n → k ≤ n → ∀ τ : WirdanePattern,
    ∃ e : ↥(wirdaneCumulativeFamily .p312 n k) ≃ ↥(wirdaneCumulativeFamily τ n k),
      ∀ π : ↥(wirdaneCumulativeFamily .p312 n k),
        (e π).val = wirdaneSymmetry τ π.val ∧
          wirdaneSelectedStatistic τ (e π).val = wirdaneInv π.val
