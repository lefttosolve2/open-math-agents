import OMAStatements.S_arxiv_2002_03615

open Dynamics Filter

theorem OMA.solution : type_of% @OMA.S_arxiv_2002_03615.main := by
  classical
  intro X _ _ f ⟨b, hb₀, hb, bound⟩ ε hε
  obtain ⟨C, _, hcover⟩ := bound (ε / 2) (by positivity)
  have ht : Tendsto (fun n : ℕ => (n : ℝ) ^ (1 - b)) atTop atTop :=
    (tendsto_rpow_atTop (sub_pos.mpr hb)).comp tendsto_natCast_atTop_atTop
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp (ht.eventually_gt_atTop C)
  let n := n₀ + 1
  have hn : 0 < n := Nat.succ_pos _
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  have hnlarge : C * (n : ℝ) ^ b < (n : ℝ) := by
    have h := mul_lt_mul_of_pos_right (hn₀ n (by dsimp only [n]; omega))
      (Real.rpow_pos_of_pos hnR b)
    rwa [← Real.rpow_add hnR, sub_add_cancel, Real.rpow_one] at h
  obtain ⟨S, hS, hsize⟩ := hcover n hn
  refine ⟨n, hn, fun x => ?_⟩
  by_contra! hno
  let orbit (i : Fin n) := (f.symm : X → X)^[i.val] x
  have hcancel : Function.LeftInverse (f : X → X) (f.symm : X → X) := f.apply_symm_apply
  have htime (i : Fin n) (k : ℕ) (hik : i.val ≤ k) :
      (f : X → X)^[k] (orbit i) = (f : X → X)^[k - i.val] x := by
    calc
      _ = (f : X → X)^[(k - i.val) + i.val] (orbit i) := by rw [Nat.sub_add_cancel hik]
      _ = _ := by
        rw [Function.iterate_add_apply, hcancel.iterate i.val x]
  have hchoose (i : Fin n) : ∃ y : S, ∀ k < n,
      dist ((f : X → X)^[k] (orbit i)) ((f : X → X)^[k] y.val) < ε / 2 := by
    obtain ⟨y, hy, hb⟩ := hS (x := orbit i) (Set.mem_univ _)
    exact ⟨⟨y, hy⟩, mem_dynEntourage.mp hb⟩
  choose center hcenter using hchoose
  have hsep (i j : Fin n) (hij : i < j) : center i ≠ center j := by
    intro heq
    have h₁ := hcenter i j.val j.isLt
    have h₂ := hcenter j j.val j.isLt
    rw [heq] at h₁
    have ht₁ := htime i j.val (le_of_lt hij)
    have ht₂ := htime j j.val le_rfl
    rw [Nat.sub_self, Function.iterate_zero_apply] at ht₂
    rw [ht₁] at h₁
    rw [ht₂] at h₂
    have hdist := dist_triangle ((f : X → X)^[j.val] (orbit i))
      ((f : X → X)^[j.val] (center j).val) ((f : X → X)^[j.val] (orbit j))
    rw [dist_comm ((f : X → X)^[j.val] (center j).val), ht₁, ht₂, dist_comm] at hdist
    have hd : dist x ((f : X → X)^[j.val - i.val] x) ≤ ε := by linarith
    exact (not_lt_of_ge hd) (hno _ (by omega) (by have := j.isLt; omega))
  have hinj : Function.Injective center := by
    intro i j heq
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · exact (hsep i j hlt heq).elim
    · rfl
    · exact (hsep j i hgt heq.symm).elim
  have hcard : n ≤ S.card := by simpa using Fintype.card_le_of_injective center hinj
  have hcardR : (n : ℝ) ≤ S.card := by exact_mod_cast hcard
  linarith
