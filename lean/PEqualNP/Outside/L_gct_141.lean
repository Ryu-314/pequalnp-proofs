import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_gct_141 : (∃ S : Finset ℝ, 7 ≤ S.card ∧ ∀ x ∈ S, 0 < x ∧ (26281829643807702458406 * x ^ 18 - 315357758844690494658 * x ^ 35) * (7705 + 21 * x ^ 25) - (-150303984092195142770 + 673011295193275874620 * x ^ 4) * (8817 + 375016 * x ^ 13) = 0) := by
  obtain ⟨F, hF⟩ : ∃ F : ℝ → ℝ, ∀ x, F x = (26281829643807702458406 * x ^ 18 - 315357758844690494658 * x ^ 35) * (7705 + 21 * x ^ 25) - (-150303984092195142770 + 673011295193275874620 * x ^ 4) * (8817 + 375016 * x ^ 13) := ⟨fun x => (26281829643807702458406 * x ^ 18 - 315357758844690494658 * x ^ 35) * (7705 + 21 * x ^ 25) - (-150303984092195142770 + 673011295193275874620 * x ^ 4) * (8817 + 375016 * x ^ 13), fun _ => rfl⟩
  have hc : Continuous F := by
    have h : F = fun x => (26281829643807702458406 * x ^ 18 - 315357758844690494658 * x ^ 35) * (7705 + 21 * x ^ 25) - (-150303984092195142770 + 673011295193275874620 * x ^ 4) * (8817 + 375016 * x ^ 13) := funext hF
    rw [h]
    fun_prop
  have v0 : (0:ℝ) < F (191/250) := by rw [hF]; norm_num
  have v1 : F (153/200) < (0:ℝ) := by rw [hF]; norm_num
  have v2 : (0:ℝ) < F (71/80) := by rw [hF]; norm_num
  have v3 : F (47/50) < (0:ℝ) := by rw [hF]; norm_num
  have v4 : (0:ℝ) < F (403/400) := by rw [hF]; norm_num
  have v5 : F (91/80) < (0:ℝ) := by rw [hF]; norm_num
  have v6 : (0:ℝ) < F (231/200) := by rw [hF]; norm_num
  have v7 : F (29/25) < (0:ℝ) := by rw [hF]; norm_num
  obtain ⟨r1, ⟨a1, b1⟩, hr1⟩ := intermediate_value_Ioo' (by norm_num : ((191/250:ℝ)) ≤ 153/200) hc.continuousOn (show (0:ℝ) ∈ Set.Ioo (F (153/200)) (F (191/250)) from ⟨v1, v0⟩)
  obtain ⟨r2, ⟨a2, b2⟩, hr2⟩ := intermediate_value_Ioo (by norm_num : ((153/200:ℝ)) ≤ 71/80) hc.continuousOn (show (0:ℝ) ∈ Set.Ioo (F (153/200)) (F (71/80)) from ⟨v1, v2⟩)
  obtain ⟨r3, ⟨a3, b3⟩, hr3⟩ := intermediate_value_Ioo' (by norm_num : ((71/80:ℝ)) ≤ 47/50) hc.continuousOn (show (0:ℝ) ∈ Set.Ioo (F (47/50)) (F (71/80)) from ⟨v3, v2⟩)
  obtain ⟨r4, ⟨a4, b4⟩, hr4⟩ := intermediate_value_Ioo (by norm_num : ((47/50:ℝ)) ≤ 403/400) hc.continuousOn (show (0:ℝ) ∈ Set.Ioo (F (47/50)) (F (403/400)) from ⟨v3, v4⟩)
  obtain ⟨r5, ⟨a5, b5⟩, hr5⟩ := intermediate_value_Ioo' (by norm_num : ((403/400:ℝ)) ≤ 91/80) hc.continuousOn (show (0:ℝ) ∈ Set.Ioo (F (91/80)) (F (403/400)) from ⟨v5, v4⟩)
  obtain ⟨r6, ⟨a6, b6⟩, hr6⟩ := intermediate_value_Ioo (by norm_num : ((91/80:ℝ)) ≤ 231/200) hc.continuousOn (show (0:ℝ) ∈ Set.Ioo (F (91/80)) (F (231/200)) from ⟨v5, v6⟩)
  obtain ⟨r7, ⟨a7, b7⟩, hr7⟩ := intermediate_value_Ioo' (by norm_num : ((231/200:ℝ)) ≤ 29/25) hc.continuousOn (show (0:ℝ) ∈ Set.Ioo (F (29/25)) (F (231/200)) from ⟨v7, v6⟩)
  have l12 : r1 < r2 := by linarith
  have l13 : r1 < r3 := by linarith
  have l14 : r1 < r4 := by linarith
  have l15 : r1 < r5 := by linarith
  have l16 : r1 < r6 := by linarith
  have l17 : r1 < r7 := by linarith
  have l23 : r2 < r3 := by linarith
  have l24 : r2 < r4 := by linarith
  have l25 : r2 < r5 := by linarith
  have l26 : r2 < r6 := by linarith
  have l27 : r2 < r7 := by linarith
  have l34 : r3 < r4 := by linarith
  have l35 : r3 < r5 := by linarith
  have l36 : r3 < r6 := by linarith
  have l37 : r3 < r7 := by linarith
  have l45 : r4 < r5 := by linarith
  have l46 : r4 < r6 := by linarith
  have l47 : r4 < r7 := by linarith
  have l56 : r5 < r6 := by linarith
  have l57 : r5 < r7 := by linarith
  have l67 : r6 < r7 := by linarith
  have hcard : ({r1, r2, r3, r4, r5, r6, r7} : Finset ℝ).card = 7 := by
    simp [Finset.card_insert_eq_ite, l12.ne, l13.ne, l14.ne, l15.ne, l16.ne, l17.ne, l23.ne, l24.ne, l25.ne, l26.ne, l27.ne, l34.ne, l35.ne, l36.ne, l37.ne, l45.ne, l46.ne, l47.ne, l56.ne, l57.ne, l67.ne]
  have key : ∀ r : ℝ, 0 < r → F r = 0 → 0 < r ∧ (26281829643807702458406 * r ^ 18 - 315357758844690494658 * r ^ 35) * (7705 + 21 * r ^ 25) - (-150303984092195142770 + 673011295193275874620 * r ^ 4) * (8817 + 375016 * r ^ 13) = 0 := by
    intro r h0 h
    rw [hF] at h
    exact ⟨h0, h⟩
  refine ⟨{r1, r2, r3, r4, r5, r6, r7}, hcard.ge, ?_⟩
  intro x hx
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact key _ (by linarith) hr1
  · exact key _ (by linarith) hr2
  · exact key _ (by linarith) hr3
  · exact key _ (by linarith) hr4
  · exact key _ (by linarith) hr5
  · exact key _ (by linarith) hr6
  · exact key _ (by linarith) hr7
