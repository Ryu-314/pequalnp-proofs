import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_4478 : (¬ (let bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0
let InHull : (k : Nat) → Finset (Fin 4 → Bool) → (Fin 4 → Bool) → Prop := fun k R x =>
  ∃ c : (Fin 4 → Bool) → ZMod k,
    (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)
let hull : (k : Nat) → Finset (Fin 4 → Bool) → Finset (Fin 4 → Bool) := fun k R =>
  @Finset.filter (Fin 4 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
    Finset.univ
let rel : Finset (Fin 4 → Bool) :=
  Finset.univ.filter (fun p => ((∑ i : Fin 4, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({1, 3, 5, 10, 12, 14} : Finset Nat) ↔ (0 : Nat) = 1))
rel = hull 3 rel)) := by
  intro h
  dsimp only at h
  let p0 : Fin 4 → Bool := fun _ => false
  let p2 : Fin 4 → Bool := fun i => i = 1
  let p8 : Fin 4 → Bool := fun i => i = 3
  let p10 : Fin 4 → Bool := fun i => i = 1 ∨ i = 3
  have hp0 : p0 ∈ Finset.univ.filter (fun p => ((∑ i : Fin 4, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({1, 3, 5, 10, 12, 14} : Finset Nat) ↔ (0 : Nat) = 1)) := by decide
  have hp2 : p2 ∈ Finset.univ.filter (fun p => ((∑ i : Fin 4, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({1, 3, 5, 10, 12, 14} : Finset Nat) ↔ (0 : Nat) = 1)) := by decide
  have hp8 : p8 ∈ Finset.univ.filter (fun p => ((∑ i : Fin 4, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({1, 3, 5, 10, 12, 14} : Finset Nat) ↔ (0 : Nat) = 1)) := by decide
  have hp10_not : p10 ∉ Finset.univ.filter (fun p => ((∑ i : Fin 4, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({1, 3, 5, 10, 12, 14} : Finset Nat) ↔ (0 : Nat) = 1)) := by decide
  have hp10_ex : ∃ c : (Fin 4 → Bool) → ZMod 3, (∑ p ∈ Finset.univ.filter (fun p => ((∑ i : Fin 4, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({1, 3, 5, 10, 12, 14} : Finset Nat) ↔ (0 : Nat) = 1)), c p) = 1 ∧ ∀ i, (∑ p ∈ Finset.univ.filter (fun p => ((∑ i : Fin 4, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({1, 3, 5, 10, 12, 14} : Finset Nat) ↔ (0 : Nat) = 1)), c p * (if p i = true then (1 : ZMod 3) else 0)) = (if p10 i = true then (1 : ZMod 3) else 0) := by
    refine ⟨fun p => if p = p0 then 2 else if p = p2 then 1 else if p = p8 then 1 else 0, ?_, ?_⟩
    · have h12 : p0 ≠ p2 := by decide
      have h18 : p0 ≠ p8 := by decide
      have h28 : p2 ≠ p8 := by decide
      rw [← Finset.add_sum_erase _ _ hp0]
      have hp2' : p2 ∈ (Finset.univ.filter (fun p => ((∑ i : Fin 4, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({1, 3, 5, 10, 12, 14} : Finset Nat) ↔ (0 : Nat) = 1))).erase p0 := Finset.mem_erase.mpr ⟨h12.symm, hp2⟩
      rw [← Finset.add_sum_erase _ _ hp2']
      have hp8' : p8 ∈ ((Finset.univ.filter (fun p => ((∑ i : Fin 4, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({1, 3, 5, 10, 12, 14} : Finset Nat) ↔ (0 : Nat) = 1))).erase p0).erase p2 := Finset.mem_erase.mpr ⟨h28.symm, Finset.mem_erase.mpr ⟨h18.symm, hp8⟩⟩
      rw [← Finset.add_sum_erase _ _ hp8']
      have hzero : ∑ x ∈ (((Finset.univ.filter (fun p => ((∑ i : Fin 4, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({1, 3, 5, 10, 12, 14} : Finset Nat) ↔ (0 : Nat) = 1))).erase p0).erase p2).erase p8, (if x = p0 then (2 : ZMod 3) else if x = p2 then 1 else if x = p8 then 1 else 0) = 0 := by
        apply Finset.sum_eq_zero
        intro x hx
        simp only [Finset.mem_erase] at hx
        rcases hx with ⟨hx8, hx2, hx0, _⟩
        simp [hx0, hx2, hx8]
      rw [hzero]
      simp only [↓reduceIte, h28.symm, h18.symm, h12.symm, add_zero]
      decide
    · intro i
      have h12 : p0 ≠ p2 := by decide
      have h18 : p0 ≠ p8 := by decide
      have h28 : p2 ≠ p8 := by decide
      rw [← Finset.add_sum_erase _ _ hp0]
      have hp2' : p2 ∈ (Finset.univ.filter (fun p => ((∑ i : Fin 4, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({1, 3, 5, 10, 12, 14} : Finset Nat) ↔ (0 : Nat) = 1))).erase p0 := Finset.mem_erase.mpr ⟨h12.symm, hp2⟩
      rw [← Finset.add_sum_erase _ _ hp2']
      have hp8' : p8 ∈ ((Finset.univ.filter (fun p => ((∑ i : Fin 4, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({1, 3, 5, 10, 12, 14} : Finset Nat) ↔ (0 : Nat) = 1))).erase p0).erase p2 := Finset.mem_erase.mpr ⟨h28.symm, Finset.mem_erase.mpr ⟨h18.symm, hp8⟩⟩
      rw [← Finset.add_sum_erase _ _ hp8']
      have hzero : ∑ x ∈ (((Finset.univ.filter (fun p => ((∑ i : Fin 4, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({1, 3, 5, 10, 12, 14} : Finset Nat) ↔ (0 : Nat) = 1))).erase p0).erase p2).erase p8, (if x = p0 then (2 : ZMod 3) else if x = p2 then 1 else if x = p8 then 1 else 0) * (if x i = true then (1 : ZMod 3) else 0) = 0 := by
        apply Finset.sum_eq_zero
        intro x hx
        simp only [Finset.mem_erase] at hx
        rcases hx with ⟨hx8, hx2, hx0, _⟩
        simp [hx0, hx2, hx8]
      rw [hzero]
      fin_cases i <;> decide
  have hp10_hull : p10 ∈ @Finset.filter (Fin 4 → Bool) (fun x => ∃ c : (Fin 4 → Bool) → ZMod 3, (∑ p ∈ Finset.univ.filter (fun p => ((∑ i : Fin 4, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({1, 3, 5, 10, 12, 14} : Finset Nat) ↔ (0 : Nat) = 1)), c p) = 1 ∧ ∀ i, (∑ p ∈ Finset.univ.filter (fun p => ((∑ i : Fin 4, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({1, 3, 5, 10, 12, 14} : Finset Nat) ↔ (0 : Nat) = 1)), c p * (if p i = true then (1 : ZMod 3) else 0)) = (if x i = true then (1 : ZMod 3) else 0)) (fun _ => Classical.propDecidable _) Finset.univ := by
    exact (@Finset.mem_filter (Fin 4 → Bool) _ (fun _ => Classical.propDecidable _) Finset.univ p10).mpr ⟨Finset.mem_univ p10, hp10_ex⟩
  have hp10_rel : p10 ∈ Finset.univ.filter (fun p => ((∑ i : Fin 4, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({1, 3, 5, 10, 12, 14} : Finset Nat) ↔ (0 : Nat) = 1)) := by
    rw [h]
    exact hp10_hull
  exact hp10_not hp10_rel
