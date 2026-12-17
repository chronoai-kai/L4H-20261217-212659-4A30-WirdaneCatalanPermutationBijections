import Target
import Mathlib.Data.Finset.Prod

private theorem wirdaneSymmetry_involutive {n : ℕ} (τ : WirdanePattern) :
    Function.Involutive (wirdaneSymmetry τ : Equiv.Perm (Fin n) → Equiv.Perm (Fin n)) := by
  intro π
  ext i
  cases τ <;> simp [wirdaneSymmetry]

private theorem wirdaneRev_max_iff {n : ℕ} (i : Fin n) :
    i.rev.val = 0 ↔ i.val + 1 = n := by
  have bound := i.isLt
  rw [Fin.val_rev]
  omega

private theorem wirdaneFamily_symmetry {n k : ℕ} (τ : WirdanePattern)
    (π : Equiv.Perm (Fin n)) :
    π ∈ wirdaneCumulativeFamily .p312 n k ↔
      wirdaneSymmetry τ π ∈ wirdaneCumulativeFamily τ n k := by
  cases τ
  · rfl
  · change
      ((∀ i j l, i < j → j < l → ¬ wirdaneOccurs .p312 (π i) (π j) (π l)) ∧
        wirdaneReferenceWithin .p312 k π) ↔
      ((∀ i j l : Fin n, i < j → j < l →
        ¬ wirdaneOccurs .p213 (π i.rev) (π j.rev) (π l.rev)) ∧
        (∀ i : Fin n, (π i.rev).val + 1 = n → n - 1 - i.val ≤ k))
    constructor
    · rintro ⟨avoid, within⟩
      refine ⟨?_, ?_⟩
      · intro i j l hij hjl occurs
        exact avoid l.rev j.rev i.rev (Fin.rev_lt_rev.mpr hjl) (Fin.rev_lt_rev.mpr hij) occurs
      · intro i hi
        have bound := within i.rev hi
        rw [Fin.val_rev] at bound
        omega
    · rintro ⟨avoid, within⟩
      refine ⟨?_, ?_⟩
      · intro i j l hij hjl occurs
        apply avoid l.rev j.rev i.rev (Fin.rev_lt_rev.mpr hjl) (Fin.rev_lt_rev.mpr hij)
        simpa [wirdaneOccurs] using occurs
      · intro i hi
        have bound := within i.rev (by simpa only [Fin.rev_rev] using hi)
        have limit := i.isLt
        rw [Fin.val_rev] at bound
        omega
  · change
      ((∀ i j l, i < j → j < l → ¬ wirdaneOccurs .p312 (π i) (π j) (π l)) ∧
        wirdaneReferenceWithin .p312 k π) ↔
      ((∀ i j l : Fin n, i < j → j < l →
        ¬ wirdaneOccurs .p132 (π i).rev (π j).rev (π l).rev) ∧
        (∀ i : Fin n, (π i).rev.val = 0 → i.val ≤ k))
    simp only [wirdaneOccurs, Fin.rev_lt_rev, wirdaneReferenceWithin, wirdaneRev_max_iff]
    exact and_congr (forall_congr' fun i => forall_congr' fun j => forall_congr' fun l =>
      imp_congr_right fun _ => imp_congr_right fun _ => not_congr and_comm) Iff.rfl
  · change
      ((∀ i j l, i < j → j < l → ¬ wirdaneOccurs .p312 (π i) (π j) (π l)) ∧
        wirdaneReferenceWithin .p312 k π) ↔
      ((∀ i j l : Fin n, i < j → j < l →
        ¬ wirdaneOccurs .p231 (π i.rev).rev (π j.rev).rev (π l.rev).rev) ∧
        (∀ i : Fin n, (π i.rev).rev.val = 0 → n - 1 - i.val ≤ k))
    simp only [wirdaneRev_max_iff]
    constructor
    · rintro ⟨avoid, within⟩
      refine ⟨?_, ?_⟩
      · intro i j l hij hjl occurs
        apply avoid l.rev j.rev i.rev (Fin.rev_lt_rev.mpr hjl) (Fin.rev_lt_rev.mpr hij)
        simpa [wirdaneOccurs, and_comm] using occurs
      · intro i hi
        have bound := within i.rev hi
        rw [Fin.val_rev] at bound
        omega
    · rintro ⟨avoid, within⟩
      refine ⟨?_, ?_⟩
      · intro i j l hij hjl occurs
        apply avoid l.rev j.rev i.rev (Fin.rev_lt_rev.mpr hjl) (Fin.rev_lt_rev.mpr hij)
        simpa [wirdaneOccurs, and_comm] using occurs
      · intro i hi
        have bound := within i.rev (by simpa only [Fin.rev_rev] using hi)
        have limit := i.isLt
        rw [Fin.val_rev] at bound
        omega

private noncomputable def wirdaneAscending (n : ℕ) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun ij => ij.1 < ij.2

private theorem wirdaneAscending_card (n : ℕ) : (wirdaneAscending n).card = n.choose 2 := by
  let U : Finset (Fin n × Fin n) := Finset.univ.offDiag
  have ascending : U.filter (fun ij => ij.1 < ij.2) = wirdaneAscending n := by
    ext ij
    simp only [U, wirdaneAscending, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_offDiag]
    exact ⟨And.right, fun h => ⟨h.ne, h⟩⟩
  have descending :
      (U.filter fun ij : Fin n × Fin n => ¬ ij.1 < ij.2).card = (wirdaneAscending n).card := by
    apply Finset.card_equiv (Equiv.prodComm _ _)
    intro ij
    simp only [U, wirdaneAscending, Equiv.prodComm_apply, Finset.mem_filter, Finset.mem_univ,
      true_and, Finset.mem_offDiag]
    exact ⟨fun h => lt_of_le_of_ne (le_of_not_gt h.2) h.1.symm, fun h => ⟨h.ne.symm, h.not_gt⟩⟩
  have split := Finset.card_filter_add_card_filter_not (s := U)
    (fun ij : Fin n × Fin n => ij.1 < ij.2)
  rw [ascending, descending] at split
  have size : U.card = n * (n - 1) := by
    simp [U, Nat.mul_sub_left_distrib]
  rw [size] at split
  rw [Nat.choose_two_right]
  omega

private noncomputable def wirdaneInversions {n : ℕ} (π : Equiv.Perm (Fin n)) :
    Finset (Fin n × Fin n) := wirdaneAscending n |>.filter fun ij => π ij.2 < π ij.1

private noncomputable def wirdaneCoinversions {n : ℕ} (π : Equiv.Perm (Fin n)) :
    Finset (Fin n × Fin n) := wirdaneAscending n |>.filter fun ij => π ij.1 < π ij.2

private theorem wirdaneInv_eq_card {n : ℕ} (π : Equiv.Perm (Fin n)) :
    wirdaneInv π = (wirdaneInversions π).card := by
  unfold wirdaneInv wirdaneInversions wirdaneAscending
  rw [Finset.filter_filter]

private theorem wirdane_inversions_add_coinversions {n : ℕ} (π : Equiv.Perm (Fin n)) :
    wirdaneInv π + (wirdaneCoinversions π).card = n.choose 2 := by
  have rest :
      (wirdaneAscending n).filter (fun ij => ¬ π ij.2 < π ij.1) = wirdaneCoinversions π := by
    ext ij
    simp only [wirdaneAscending, wirdaneCoinversions, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun h => ⟨h.1, ?_⟩, fun h => ⟨h.1, h.2.not_gt⟩⟩
    exact lt_of_le_of_ne (le_of_not_gt h.2) (fun he => h.1.ne (π.injective he))
  have split := Finset.card_filter_add_card_filter_not (s := wirdaneAscending n)
    (fun ij : Fin n × Fin n => π ij.2 < π ij.1)
  rw [rest, wirdaneAscending_card] at split
  simpa only [wirdaneInv_eq_card, wirdaneInversions] using split

private def wirdaneReversePair (n : ℕ) : Fin n × Fin n ≃ Fin n × Fin n :=
  (Equiv.prodComm _ _).trans (Equiv.prodCongr Fin.revPerm Fin.revPerm)

private theorem wirdaneInv_reverse {n : ℕ} (π : Equiv.Perm (Fin n)) :
    wirdaneInv (Fin.revPerm.trans π) = (wirdaneCoinversions π).card := by
  rw [wirdaneInv_eq_card]
  apply Finset.card_equiv (wirdaneReversePair n)
  intro ij
  simp [wirdaneReversePair, wirdaneCoinversions, wirdaneInversions, wirdaneAscending,
    Fin.rev_lt_rev]

private theorem wirdaneInv_complement {n : ℕ} (π : Equiv.Perm (Fin n)) :
    wirdaneInv (π.trans Fin.revPerm) = (wirdaneCoinversions π).card := by
  rw [wirdaneInv_eq_card]
  congr 1
  ext ij
  simp [wirdaneCoinversions, wirdaneInversions, Fin.rev_lt_rev]

private theorem wirdaneInv_reverse_complement {n : ℕ} (π : Equiv.Perm (Fin n)) :
    wirdaneInv ((Fin.revPerm.trans π).trans Fin.revPerm) = wirdaneInv π := by
  rw [wirdaneInv_eq_card, wirdaneInv_eq_card]
  apply Finset.card_equiv (wirdaneReversePair n)
  intro ij
  simp [wirdaneReversePair, wirdaneInversions, wirdaneAscending, Fin.rev_lt_rev]

private theorem wirdaneStatistic_symmetry {n : ℕ} (τ : WirdanePattern)
    (π : Equiv.Perm (Fin n)) :
    wirdaneSelectedStatistic τ (wirdaneSymmetry τ π) = wirdaneInv π := by
  have sum := wirdane_inversions_add_coinversions π
  cases τ
  · rfl
  · change n.choose 2 - wirdaneInv (Fin.revPerm.trans π) = wirdaneInv π
    rw [wirdaneInv_reverse]
    omega
  · change n.choose 2 - wirdaneInv (π.trans Fin.revPerm) = wirdaneInv π
    rw [wirdaneInv_complement]
    omega
  · exact wirdaneInv_reverse_complement π

theorem wishpool_solution : wishpool_target_prop := by
  intro n k _ _ τ
  have invol := wirdaneSymmetry_involutive (n := n) τ
  let e : ↥(wirdaneCumulativeFamily .p312 n k) ≃ ↥(wirdaneCumulativeFamily τ n k) :=
    { toFun := fun π => ⟨wirdaneSymmetry τ π.val, (wirdaneFamily_symmetry τ π.val).mp π.property⟩
      invFun := fun σ => ⟨wirdaneSymmetry τ σ.val, (wirdaneFamily_symmetry τ _).mpr
        (by simpa only [invol σ.val] using σ.property)⟩
      left_inv := fun π => Subtype.ext (invol π.val)
      right_inv := fun σ => Subtype.ext (invol σ.val) }
  exact ⟨e, fun π => ⟨rfl, wirdaneStatistic_symmetry τ π.val⟩⟩
