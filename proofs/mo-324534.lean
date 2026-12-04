import OMAStatements.S_mo_324534
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Tactic.Linarith

namespace OMA.P_mo_324534

open OMA.S_mo_324534

/-- Every row of `cyclicBand n w` hits `j` iff `(j + n - i) % n < w` (since `w ≤ n`). -/
private lemma cyclicBand_mulVec_zero {n w : ℕ} (hw : 2 ≤ w) (hwn : w ≤ n) (hg : 1 < Nat.gcd n w) :
    ∃ v : Fin n → ℤ, v ≠ 0 ∧ (cyclicBand n w).mulVec v = 0 := by
  set d := Nat.gcd n w
  have hd2 : 2 ≤ d := hg
  have hd_pos : 0 < d := by omega
  have hdn : d ∣ n := Nat.gcd_dvd_left n w
  have hdw : d ∣ w := Nat.gcd_dvd_right n w
  let v : Fin n → ℤ := fun j =>
    if j.val % d = 0 then 1 else if j.val % d = 1 then -1 else 0
  have hv_ne : v ≠ 0 := by
    intro h0
    have hval := congrFun h0 ⟨0, by omega⟩
    dsimp only [v] at hval
    simp [Nat.zero_mod] at hval
  refine ⟨v, hv_ne, ?_⟩
  ext i
  simp only [Matrix.mulVec, dotProduct, cyclicBand, Matrix.of_apply, Pi.zero_apply]
  -- Map t : Fin w ↦ ⟨(i.val + t.val) % n, ...⟩ is injective since w ≤ n!
  let idx : Fin w → Fin n := fun t => ⟨(i.val + t.val) % n, Nat.mod_lt _ (by omega)⟩
  have hidx_inj : Function.Injective idx := by
    intro t₁ t₂ heq
    have hmod : (i.val + t₁.val) % n = (i.val + t₂.val) % n := congrArg Fin.val heq
    apply Fin.ext
    have h1 := t₁.isLt; have h2 := t₂.isLt
    have hmod' : (i.val + t₁.val) % n = (i.val + t₂.val) % n := hmod
    -- Since |t₁ - t₂| < w ≤ n, equal mod n forces t₁ = t₂!
    have hsub1 : i.val + t₁.val < n ∨ n ≤ i.val + t₁.val := lt_or_ge _ _
    have hsub2 : i.val + t₂.val < n ∨ n ≤ i.val + t₂.val := lt_or_ge _ _
    have hlt1 : i.val + t₁.val < 2 * n := by omega
    have hlt2 : i.val + t₂.val < 2 * n := by omega
    rcases hsub1 with h1a | h1b <;> rcases hsub2 with h2a | h2b
    · rw [Nat.mod_eq_of_lt h1a, Nat.mod_eq_of_lt h2a] at hmod'; omega
    · rw [Nat.mod_eq_of_lt h1a, Nat.mod_eq_sub_mod h2b, Nat.mod_eq_of_lt (by omega)] at hmod'; omega
    · rw [Nat.mod_eq_sub_mod h1b, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt h2a] at hmod'; omega
    · rw [Nat.mod_eq_sub_mod h1b, Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_sub_mod h2b, Nat.mod_eq_of_lt (by omega)] at hmod'; omega
  have hsum_eq : (∑ j : Fin n, (if ∃ t < w, (i.val + t) % n = j.val then (1 : ℤ) else 0) * v j) =
      ∑ t : Fin w, v (idx t) := by
    have hfilter : (∑ j : Fin n, (if ∃ t < w, (i.val + t) % n = j.val then (1 : ℤ) else 0) * v j) =
        ∑ j ∈ (Finset.univ : Finset (Fin w)).image idx, v j := by
      have hite : ∀ j : Fin n, (if ∃ t < w, (i.val + t) % n = j.val then (1 : ℤ) else 0) * v j =
          if ∃ t < w, (i.val + t) % n = j.val then v j else 0 := fun j => by
        split_ifs <;> simp
      simp_rw [hite]
      rw [← Finset.sum_filter]
      have hset : (Finset.univ.filter fun j : Fin n => ∃ t < w, (i.val + t) % n = j.val) =
          (Finset.univ : Finset (Fin w)).image idx := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        constructor
        · rintro ⟨t, ht, heq⟩; exact ⟨⟨t, ht⟩, Fin.ext heq⟩
        · rintro ⟨t, rfl⟩; exact ⟨t.val, t.isLt, rfl⟩
      rw [hset]
    rw [hfilter, Finset.sum_image (fun a _ b _ hab => hidx_inj hab)]
  rw [hsum_eq]
  -- Since d ∣ n, (idx t).val % d = (i.val + t.val) % d!
  have hmod_d : ∀ t : Fin w, (idx t).val % d = (i.val + t.val) % d := fun t => by
    dsimp only [idx]
    exact Nat.mod_mod_of_dvd (i.val + t.val) hdn
  -- Write w = d * k; partition Fin w into k blocks of length d, each summing to 0!
  rcases hdw with ⟨k, hk⟩
  have hblock : ∀ a : ℕ, (∑ r ∈ Finset.range d,
      (if (a + r) % d = 0 then (1 : ℤ) else if (a + r) % d = 1 then -1 else 0)) = 0 := by
    intro a
    -- Bijection r ↦ (a + r) % d on Finset.range d!
    let f : ℕ → ℤ := fun u => if u = 0 then 1 else if u = 1 then -1 else 0
    have hbij : (∑ r ∈ Finset.range d, f ((a + r) % d)) = ∑ u ∈ Finset.range d, f u := by
      refine Finset.sum_nbij (fun r => (a + r) % d) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro r _; exact Finset.mem_range.mpr (Nat.mod_lt _ hd_pos)
      · intro r₁ hr₁ r₂ hr₂ hEq
        rw [Finset.mem_coe, Finset.mem_range] at hr₁ hr₂
        have h1 : (a % d + r₁) % d = (a % d + r₂) % d := by
          simpa [Nat.add_mod] using hEq
        set c := a % d
        have hc : c < d := Nat.mod_lt a hd_pos
        rcases lt_or_ge (c + r₁) d with h1a | h1b <;>
        rcases lt_or_ge (c + r₂) d with h2a | h2b
        · rw [Nat.mod_eq_of_lt h1a, Nat.mod_eq_of_lt h2a] at h1; omega
        · rw [Nat.mod_eq_of_lt h1a, Nat.mod_eq_sub_mod h2b, Nat.mod_eq_of_lt (by omega)] at h1; omega
        · rw [Nat.mod_eq_sub_mod h1b, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt h2a] at h1; omega
        · rw [Nat.mod_eq_sub_mod h1b, Nat.mod_eq_of_lt (by omega),
            Nat.mod_eq_sub_mod h2b, Nat.mod_eq_of_lt (by omega)] at h1; omega
      · intro u hu
        rw [Finset.mem_coe, Finset.mem_range] at hu
        let r := (u + d - a % d) % d
        refine ⟨r, Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.mod_lt _ hd_pos)), ?_⟩
        dsimp only [r]
        have ha := Nat.mod_lt a hd_pos
        calc (a + (u + d - a % d) % d) % d
            = (a % d + (u + d - a % d) % d % d) % d := Nat.add_mod _ _ _
          _ = (a % d % d + (u + d - a % d) % d) % d := by rw [Nat.mod_mod, Nat.mod_mod]
          _ = (a % d + (u + d - a % d)) % d := (Nat.add_mod _ _ _).symm
          _ = (u + d) % d := by congr 1; omega
          _ = u := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt hu]
    change (∑ r ∈ Finset.range d, f ((a + r) % d)) = 0
    rw [hbij]
    have h01 : ({0, 1} : Finset ℕ) ⊆ Finset.range d := by
      intro u hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rw [Finset.mem_range]; omega
    rw [← Finset.sum_subset h01 (fun u _ hu => by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu
      simp [f, hu.1, hu.2])]
    rw [Finset.sum_pair (by decide : (0 : ℕ) ≠ 1)]
    simp [f]
  have hsum_range : (∑ t : Fin w, v (idx t)) =
      ∑ t ∈ Finset.range w, (if (i.val + t) % d = 0 then (1 : ℤ) else if (i.val + t) % d = 1 then -1 else 0) := by
    have h1 : ∀ t : Fin w, v (idx t) =
        if (i.val + t.val) % d = 0 then (1 : ℤ) else if (i.val + t.val) % d = 1 then -1 else 0 := by
      intro t; dsimp only [v]; rw [hmod_d t]
    simp_rw [h1]
    exact Fin.sum_univ_eq_sum_range (fun t => if (i.val + t) % d = 0 then (1 : ℤ) else if (i.val + t) % d = 1 then -1 else 0) w
  rw [hsum_range, hk]
  -- Induction on k: ∑_{t < d * k} g(i + t) = 0!
  clear hk hsum_range hsum_eq hidx_inj idx hmod_d v hv_ne
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, ih, zero_add]
    have hrew : ∀ r, i.val + (d * k + r) = (i.val + d * k) + r := fun r => by ring
    simp_rw [hrew]
    exact hblock (i.val + d * k)

theorem solution :
    ∀ n w : ℕ, 2 ≤ w → w ≤ n → 1 < Nat.gcd n w → (cyclicBand n w).det = 0 := by
  intro n w hw hwn hg
  obtain ⟨v, hv_ne, hv0⟩ := cyclicBand_mulVec_zero hw hwn hg
  have hadj := Matrix.adjugate_mul (cyclicBand n w)
  have h1 : ((cyclicBand n w).adjugate * cyclicBand n w).mulVec v = 0 := by
    rw [← Matrix.mulVec_mulVec, hv0, Matrix.mulVec_zero]
  rw [hadj, Matrix.smul_mulVec, Matrix.one_mulVec] at h1
  exact (smul_eq_zero.mp h1).resolve_right hv_ne

end OMA.P_mo_324534

theorem OMA.solution : type_of% @OMA.S_mo_324534.main :=
  OMA.P_mo_324534.solution
