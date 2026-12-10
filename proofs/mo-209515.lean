import OMAStatements.S_mo_209515

namespace OMA.P_mo_209515

open OMA.S_mo_209515

lemma sum_pm_one_mod_two {α : Type*} (s : Finset α) (f : α → ℤ)
    (hf : ∀ x ∈ s, f x = 1 ∨ f x = -1) :
    (∑ x ∈ s, f x) % 2 = (s.card : ℤ) % 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha, Nat.cast_add, Nat.cast_one]
    have hfa := hf a (Finset.mem_insert_self a t)
    have iht := ih (fun x hx => hf x (Finset.mem_insert_of_mem hx))
    rcases hfa with h1 | hneg1
    · rw [h1]; omega
    · rw [hneg1]; omega

lemma even_of_conference {n : ℕ} (hn : 2 ≤ n) (C : Matrix (Fin n) (Fin n) ℤ)
    (hC : IsConferenceMatrix C) : Even n := by
  rcases hC with ⟨hdiag, hoff, hmul⟩
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have hne : i0 ≠ i1 := by
    intro h
    have := congrArg Fin.val h
    simp [i0, i1] at this
  have h01 : (C * C.transpose) i0 i1 = 0 := by
    rw [hmul]
    simp [Matrix.smul_apply, hne]
  rw [Matrix.mul_apply] at h01
  simp only [Matrix.transpose_apply] at h01
  let s : Finset (Fin n) := (Finset.univ.erase i0).erase i1
  let f : Fin n → ℤ := fun k => C i0 k * C i1 k
  have hsum_eq : ∑ k : Fin n, f k = ∑ k ∈ s, f k := by
    have h1 : f i0 + ∑ k ∈ Finset.univ.erase i0, f k = ∑ k : Fin n, f k :=
      Finset.add_sum_erase Finset.univ f (Finset.mem_univ i0)
    have hi1_mem : i1 ∈ Finset.univ.erase i0 :=
      Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ i1⟩
    have h2 : f i1 + ∑ k ∈ s, f k = ∑ k ∈ Finset.univ.erase i0, f k :=
      Finset.add_sum_erase (Finset.univ.erase i0) f hi1_mem
    have hf0 : f i0 = 0 := by simp [f, hdiag i0]
    have hf1 : f i1 = 0 := by simp [f, hdiag i1]
    linarith
  change ∑ k : Fin n, f k = 0 at h01
  rw [hsum_eq] at h01
  have hpm : ∀ k ∈ s, f k = 1 ∨ f k = -1 := by
    intro k hk
    have hk1 : k ≠ i1 := (Finset.mem_erase.mp hk).1
    have hk0 : k ≠ i0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
    dsimp only [f]
    rcases hoff i0 k hk0.symm with h0 | h0 <;> rcases hoff i1 k hk1.symm with h1 | h1 <;>
      simp [h0, h1]
  have hmod := sum_pm_one_mod_two s f hpm
  rw [h01] at hmod
  have hcard : s.card = n - 2 := by
    have hi1_mem : i1 ∈ Finset.univ.erase i0 :=
      Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ i1⟩
    rw [Finset.card_erase_of_mem hi1_mem, Finset.card_erase_of_mem (Finset.mem_univ i0),
        Finset.card_univ, Fintype.card_fin]
    omega
  rw [hcard] at hmod
  rw [Nat.even_iff]
  omega

lemma equiv_conference {n : ℕ} (C : Matrix (Fin n) (Fin n) ℤ)
    (s : Fin n → ℤ) (σ : Equiv.Perm (Fin n))
    (hC : IsConferenceMatrix C) (hs : ∀ i, s i = 1 ∨ s i = -1) :
    IsConferenceMatrix (Matrix.of fun i j => s i * s j * C (σ i) (σ j)) := by
  rcases hC with ⟨hdiag, hoff, hmul⟩
  have hsq : ∀ i, s i * s i = 1 := by
    intro i
    rcases hs i with h | h <;> simp [h]
  refine ⟨?_, ?_, ?_⟩
  · intro i
    simp [hdiag (σ i)]
  · intro i j hij
    have hσ : σ i ≠ σ j := fun h => hij (σ.injective h)
    rcases hs i with hi | hi <;> rcases hs j with hj | hj <;>
      rcases hoff (σ i) (σ j) hσ with hc | hc <;> simp [hi, hj, hc]
  · ext i j
    rw [Matrix.mul_apply]
    simp only [Matrix.transpose_apply, Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply]
    have hterm : ∀ k : Fin n,
        (s i * s k * C (σ i) (σ k)) * (s j * s k * C (σ j) (σ k)) =
          s i * s j * (C (σ i) (σ k) * C (σ j) (σ k)) := by
      intro k
      calc (s i * s k * C (σ i) (σ k)) * (s j * s k * C (σ j) (σ k))
          = s i * s j * (s k * s k) * (C (σ i) (σ k) * C (σ j) (σ k)) := by ring
        _ = s i * s j * (C (σ i) (σ k) * C (σ j) (σ k)) := by rw [hsq k]; ring
    simp_rw [hterm, ← Finset.mul_sum]
    have hreidx : ∑ k : Fin n, C (σ i) (σ k) * C (σ j) (σ k) =
        ∑ k : Fin n, C (σ i) k * C (σ j) k :=
      Equiv.sum_comp σ (fun k => C (σ i) k * C (σ j) k)
    rw [hreidx]
    have hprod := congrFun (congrFun hmul (σ i)) (σ j)
    rw [Matrix.mul_apply] at hprod
    simp only [Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply] at hprod
    rw [hprod]
    by_cases hij : i = j
    · subst hij
      simp [hsq i]
    · have hσ : σ i ≠ σ j := fun h => hij (σ.injective h)
      simp [hij, hσ]

def conf2 : Matrix (Fin 2) (Fin 2) ℤ :=
  !![0, 1;
     1, 0]

def conf4 : Matrix (Fin 4) (Fin 4) ℤ :=
  !![ 0,  1,  1,  1;
     -1,  0,  1, -1;
     -1, -1,  0,  1;
     -1,  1, -1,  0]

def conf6 : Matrix (Fin 6) (Fin 6) ℤ :=
  !![ 0,  1,  1,  1,  1,  1;
      1,  0,  1, -1, -1,  1;
      1,  1,  0,  1, -1, -1;
      1, -1,  1,  0,  1, -1;
      1, -1, -1,  1,  0,  1;
      1,  1, -1, -1,  1,  0]

lemma conf2_ok : IsConferenceMatrix conf2 := by
  refine ⟨?_, ?_, ?_⟩
  · intro i; fin_cases i <;> decide
  · intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [conf2]
  · ext i j; fin_cases i <;> fin_cases j <;> decide

lemma conf4_ok : IsConferenceMatrix conf4 := by
  refine ⟨?_, ?_, ?_⟩
  · intro i; fin_cases i <;> decide
  · intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [conf4]
  · ext i j; fin_cases i <;> fin_cases j <;> decide

lemma conf6_ok : IsConferenceMatrix conf6 := by
  refine ⟨?_, ?_, ?_⟩
  · intro i; fin_cases i <;> decide
  · intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [conf6]
  · ext i j; fin_cases i <;> fin_cases j <;> decide

end OMA.P_mo_209515

theorem OMA.solution : type_of% @OMA.S_mo_209515.main :=
  ⟨fun _ hn C hC => OMA.P_mo_209515.even_of_conference hn C hC,
   fun _ C s σ hC hs => OMA.P_mo_209515.equiv_conference C s σ hC hs,
   ⟨OMA.P_mo_209515.conf2, OMA.P_mo_209515.conf2_ok⟩,
   ⟨OMA.P_mo_209515.conf4, OMA.P_mo_209515.conf4_ok⟩,
   ⟨OMA.P_mo_209515.conf6, OMA.P_mo_209515.conf6_ok⟩⟩
