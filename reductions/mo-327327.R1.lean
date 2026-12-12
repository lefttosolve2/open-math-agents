import OMAStatements.S_mo_327327
import Mathlib

namespace OMA.R_mo_327327_R1

open OMA.S_mo_327327 Filter
open scoped Topology

private theorem hasWord {G : Type} [Group G] {S : Finset G}
    (hS : Subgroup.closure (S : Set G) = ⊤) (x : G) :
    ∃ w : List G, w.prod = x ∧ ∀ a ∈ w, a ∈ S ∨ a⁻¹ ∈ S := by
  have hx : x ∈ Subgroup.closure (S : Set G) := hS ▸ Subgroup.mem_top x
  refine Subgroup.closure_induction ?_ ?_ ?_ ?_ hx
  · exact fun a ha => ⟨[a], by simp, by simpa using Or.inl ha⟩
  · exact ⟨[], by simp⟩
  · rintro a b _ _ ⟨u, rfl, hu⟩ ⟨v, rfl, hv⟩
    exact ⟨u ++ v, List.prod_append, fun z hz => (List.mem_append.mp hz).elim (hu z) (hv z)⟩
  · rintro a _ ⟨u, rfl, hu⟩
    refine ⟨(u.map Inv.inv).reverse, (List.prod_inv_reverse u).symm, ?_⟩
    intro z hz
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hz)
    simpa [or_comm] using hu y hy

private theorem distorted {G : Type} [Group G] [Finite (ConjClasses G)]
    {S : Finset G} (hS : Subgroup.closure (S : Set G) = ⊤) (g : G) :
    ¬ Undistorted S g := by
  rintro ⟨A, B, hA, _, hbound⟩
  let f := fun n : ℕ => ConjClasses.mk (g ^ (2 ^ n : ℕ))
  obtain ⟨i, j, hij, heq⟩ := Finite.exists_ne_map_eq_of_infinite f
  have hrepeat : ∃ i j : ℕ, i < j ∧ f i = f j := by
    rcases lt_or_gt_of_ne hij with h | h
    · exact ⟨i, j, h, heq⟩
    · exact ⟨j, i, h, heq.symm⟩
  obtain ⟨i, j, hij, heq⟩ := hrepeat
  obtain ⟨c, hc⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp heq)
  let m : ℕ := 2 ^ (j - i)
  let a : G := g ^ (2 ^ i : ℕ)
  have hm : 1 < (m : ℝ) := by
    have hmNat : 1 < m := one_lt_pow₀ (by decide : 1 < (2 : ℕ)) (by omega)
    exact_mod_cast hmNat
  have hc' : c * a * c⁻¹ = a ^ m := by
    change c * g ^ (2 ^ i : ℕ) * c⁻¹ = g ^ (2 ^ j : ℕ) at hc
    change c * g ^ (2 ^ i : ℕ) * c⁻¹ = (g ^ (2 ^ i : ℕ)) ^ m
    rw [hc, ← pow_mul]
    congr 1
    dsimp [m]
    rw [← pow_add, Nat.add_sub_of_le hij.le]
  obtain ⟨u, hu, hU⟩ := hasWord hS c
  obtain ⟨v, hv, hV⟩ := hasWord hS c⁻¹
  obtain ⟨w, hw, hW⟩ := hasWord hS a
  have hwords (k : ℕ) : ∃ l : List G, l.prod = a ^ (m ^ k) ∧
      l.length = w.length + k * (u.length + v.length) ∧
      ∀ z ∈ l, z ∈ S ∨ z⁻¹ ∈ S := by
    induction k with
    | zero => exact ⟨w, by simpa using hw, by simp, hW⟩
    | succ k ih =>
      obtain ⟨l, hl, hlen, hletters⟩ := ih
      refine ⟨u ++ l ++ v, ?_, ?_, ?_⟩
      · simp only [List.prod_append, hu, hv, hl, pow_succ]
        rw [← conj_pow, hc', ← pow_mul, Nat.mul_comm]
      · simp only [List.length_append, hlen, Nat.succ_mul]
        omega
      · intro z hz
        rcases List.mem_append.mp hz with h | h
        · exact (List.mem_append.mp h).elim (hU z) (hletters z)
        · exact hV z h
  have hzero : Tendsto (fun k : ℕ => 1 / (m : ℝ) ^ k) atTop (𝓝 0) := by
    simpa only [pow_zero] using tendsto_pow_const_div_const_pow_of_one_lt 0 hm
  have hone : Tendsto (fun k : ℕ => (k : ℝ) / (m : ℝ) ^ k) atTop (𝓝 0) := by
    simpa only [pow_one] using tendsto_pow_const_div_const_pow_of_one_lt 1 hm
  have hlim : Tendsto (fun k : ℕ =>
      (B + w.length + (k : ℝ) * (u.length + v.length)) / (m : ℝ) ^ k) atTop (𝓝 0) := by
    have h := (hzero.const_mul (B + w.length)).add (hone.const_mul (u.length + v.length : ℝ))
    have heq : (fun k : ℕ =>
        (B + w.length) * (1 / (m : ℝ) ^ k) +
          (u.length + v.length : ℝ) * ((k : ℝ) / (m : ℝ) ^ k)) =
        (fun k : ℕ => (B + w.length + (k : ℝ) * (u.length + v.length)) / (m : ℝ) ^ k) := by
      funext k
      ring
    rw [← heq]
    simpa only [mul_zero, add_zero] using h
  have hAp : 0 < A := lt_of_lt_of_le zero_lt_one hA
  obtain ⟨k, hk⟩ := (hlim.eventually_lt_const (show 0 < 1 / A by positivity)).exists
  obtain ⟨l, hl, hlen, hletters⟩ := hwords k
  let n : ℕ := 2 ^ i * m ^ k
  have hpow : g ^ n = a ^ (m ^ k) := by dsimp [n, a]; rw [pow_mul]
  have hlen' : wordLength S (g ^ n) ≤ l.length :=
    Nat.sInf_le ⟨l, rfl, hl.trans hpow.symm, hletters⟩
  have hlin := hbound (n : ℤ)
  rw [zpow_natCast, Int.cast_natCast] at hlin
  have hlenR : (wordLength S (g ^ n) : ℝ) ≤ w.length + (k : ℝ) * (u.length + v.length) := by
    rw [hlen] at hlen'
    exact_mod_cast hlen'
  have hNk : (m : ℝ) ^ k ≤ (n : ℝ) := by
    unfold n
    push_cast
    have ht : 1 ≤ (2 : ℝ) ^ i := one_le_pow₀ (by norm_num)
    nlinarith [mul_nonneg (sub_nonneg.mpr ht) (show 0 ≤ (m : ℝ) ^ k by positivity)]
  have hstrict := (div_lt_iff₀ (show 0 < (m : ℝ) ^ k by positivity)).mp hk
  have hdiv := div_le_div_of_nonneg_right hNk hAp.le
  rw [one_div_mul_eq_div] at hstrict
  linarith

/-- The finitely presented finite-conjugacy-class existence problem. -/
def H1 : Prop :=
  ∃ (G : Type) (_ : Group G), Group.IsFinitelyPresented G ∧ Infinite G ∧
    Finite (ConjClasses G)

/-- An infinite finitely presented group with finitely many conjugacy classes
cannot be torsion. -/
def H2 : Prop :=
  ∀ (G : Type) [Group G], Group.IsFinitelyPresented G → Infinite G →
    Finite (ConjClasses G) → ∃ g : G, ¬ IsOfFinOrder g

theorem main : H1 → H2 → type_of% @OMA.S_mo_327327.main := by
  intro h₁ h₂
  obtain ⟨G, grp, hp, hi, hc⟩ := h₁
  let : Group G := grp
  let : Finite (ConjClasses G) := hc
  obtain ⟨_, φ, hφ, _⟩ := hp.out
  have hfg := Group.fg_of_surjective hφ
  obtain ⟨S, hS⟩ := hfg.out
  exact ⟨G, grp, hp, h₂ G hp hi hc, S, hS, fun g _ => distorted hS g⟩

end OMA.R_mo_327327_R1
