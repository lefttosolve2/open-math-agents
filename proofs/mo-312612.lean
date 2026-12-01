import OMAStatements.S_mo_312612
open OMA.S_mo_312612
namespace OMA
private def bound : ℕ → ℕ
  | 0 => 1
  | 1 => 2
  | n + 2 => bound n * 3

private theorem product_cover {m n : ℕ} {S : Finset (Fin m → ZMod 3)}
    {T : Finset (Fin n → ZMod 3)} (hS : Covers m S) (hT : Covers n T) :
    ∃ U : Finset (Fin (m+n) → ZMod 3), Covers (m+n) U ∧ U.card ≤ S.card * T.card := by
  classical
  refine ⟨(S ×ˢ T).image (fun p => Fin.append p.1 p.2), ?_, ?_⟩
  · intro x
    obtain ⟨s, hs, hsc⟩ := hS (fun i => x (Fin.castAdd n i))
    obtain ⟨t, ht, htc⟩ := hT (fun i => x (Fin.natAdd m i))
    refine ⟨Fin.append s t, Finset.mem_image.mpr ⟨(s,t), Finset.mem_product.mpr ⟨hs,ht⟩, rfl⟩, ?_⟩
    intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simpa using hsc j
    · simpa using htc j
  · exact (Finset.card_image_le).trans (le_of_eq (Finset.card_product S T))

private theorem pair_cover : ∃ T : Finset (Fin 2 → ZMod 3), Covers 2 T ∧ T.card ≤ 3 := by
  classical
  refine ⟨Finset.univ.image (fun a : ZMod 3 => fun _ : Fin 2 => a), ?_, ?_⟩
  · intro x
    have h : ∀ x : Fin 2 → ZMod 3, ∃ a : ZMod 3, ∀ i, x i - a = 0 ∨ x i - a = 1 := by decide
    obtain ⟨a, ha⟩ := h x
    exact ⟨(fun _ => a), Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩, ha⟩
  · exact Finset.card_image_le.trans (by decide)

private theorem construction (n : ℕ) :
    ∃ T : Finset (Fin n → ZMod 3), Covers n T ∧ T.card ≤ bound n := by
  classical
  induction n using Nat.twoStepInduction with
  | zero =>
    refine ⟨{fun _ => 0}, ?_, by simp [bound]⟩
    intro x
    refine ⟨(fun _ => 0), by simp, ?_⟩
    intro i
    exact Fin.elim0 i
  | one =>
    refine ⟨({0,1} : Finset (ZMod 3)).image (fun a => fun _ : Fin 1 => a), ?_, ?_⟩
    · intro x
      have h : ∀ x : Fin 1 → ZMod 3, ∃ a ∈ ({0,1} : Finset (ZMod 3)), ∀ i, x i - a = 0 ∨ x i - a = 1 := by decide
      obtain ⟨a, ha, hax⟩ := h x
      exact ⟨(fun _ => a), Finset.mem_image.mpr ⟨a, ha, rfl⟩, hax⟩
    · exact Finset.card_image_le.trans (by decide)
  | more n hn _ =>
    obtain ⟨S, hS, hcS⟩ := hn
    obtain ⟨T, hT, hcT⟩ := pair_cover
    obtain ⟨U, hU, hcU⟩ := product_cover hS hT
    exact ⟨U, hU, hcU.trans (Nat.mul_le_mul hcS hcT)⟩
end OMA
open OMA

theorem OMA.solution : type_of% @OMA.S_mo_312612.main := by
  intro n hn
  obtain ⟨T, hT, hc⟩ := construction n
  refine ⟨T, hT, (Nat.cast_le.mpr hc).trans ?_⟩
  have hlo : 2 ≤ n := (Finset.mem_Icc.mp hn).1
  have hhi : n ≤ 20 := (Finset.mem_Icc.mp hn).2
  interval_cases n <;> norm_num [bound]
