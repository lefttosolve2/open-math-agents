import FormalConjectures.ErdosProblems.«11»

-- Reduction Erdos11.erdos_11.variants.two_pow_two.R2 of Erdős Problem 11 — two pow two
-- Credit: @vovakirdan

/-!
# Two powers from a zero-density family of one-power tests

For an odd input n choose the least t with n ≤ 2^(3^(t+2)).
Above the small cases we have 2^(3^(t+1)) < n. The powers with
positive exponents at most 2·3^t run through the units modulo 3^(t+1).
We can therefore subtract one such power to leave an odd m in
one of two progressions, neither of which needs a bound beyond n.

The two hypotheses concern ONLY these residual inputs. The estimate
sparse_tests gives an elementary density-zero certificate: for every
fixed j the number tested up to N is at most 2^(3^j)+1+2(N/3^j+1).
The cutoff is fixed while N goes to infinity, and j is arbitrary.
-/

namespace OMA.R_Erdos11_erdos_11_variants_two_pow_two_R2

def H1 : Prop :=
  ∀ t m : ℕ, Odd m → 1 < m → m ≤ 2^(3^(t+2)) → m % 3^(t+1) = 0 →
    ∃ k l : ℕ, Squarefree k ∧ m = k + 2^l

def H2 : Prop :=
  ∀ t m : ℕ, Odd m → 1 < m → m ≤ 2^(3^(t+2)) → m % 3^(t+1) = 1 →
    ∃ k l : ℕ, Squarefree k ∧ m = k + 2^l

open Finset

lemma full_order (t : ℕ) (u : (ZMod (3^(t+1)))ˣ) (hu : (u : ZMod (3^(t+1))) = 2) :
    orderOf u = 2 * 3^t := by
  have ha : orderOf (u^2) = 3^t := by
    rw [← orderOf_units, Units.val_pow_eq_pow_val, hu]
    convert ZMod.orderOf_one_add_prime Nat.prime_three (by decide) t using 2
    norm_num
  have ht : 2 ∣ orderOf u := by
    have hh : (2 : ℕ)^orderOf u ≡ 1 [MOD 3^(t+1)] := by
      rw [← ZMod.natCast_eq_natCast_iff]
      push_cast
      rw [← hu, ← Units.val_pow_eq_pow_val, pow_orderOf_eq_one, Units.val_one]
    have h3 := hh.of_dvd (show 3 ∣ 3^(t+1) from dvd_pow_self 3 (by omega))
    rw [← ZMod.natCast_eq_natCast_iff] at h3
    push_cast at h3
    exact (show orderOf (2 : ZMod 3) = 2 by
      apply orderOf_eq_prime (by decide) (by decide)) ▸ orderOf_dvd_of_pow_eq_one h3
  rw [orderOf_pow,Nat.gcd_eq_right ht] at ha
  exact (Nat.mul_div_cancel' ht).symm.trans (congrArg (2*·) ha)

lemma unit_shift (t a : ℕ) (ha : ¬ 3 ∣ a) :
    ∃ e : ℕ, 1 ≤ e ∧ e ≤ 2 * 3^t ∧ 2^e ≡ a [MOD 3^(t+1)] := by
  let u := ZMod.unitOfCoprime 2 ((show Nat.Coprime 2 3 by decide).pow_right (t+1))
  have hu : (u : ZMod (3^(t+1))) = 2 := by simp [u]
  have hor := full_order t u hu
  let v := ZMod.unitOfCoprime a ((Nat.prime_three.coprime_iff_not_dvd.mpr ha).symm.pow_right (t+1))
  have hfull : (Finset.range (orderOf u)).image (fun i => u^i) = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [Finset.card_image_of_injOn, Finset.card_range, hor, ZMod.card_units_eq_totient,
      Nat.totient_prime_pow Nat.prime_three (by omega)]
    · simp [mul_comm]
    · intro i hi j hj he
      simp only [Finset.mem_coe, Finset.mem_range] at hi hj
      change u^i=u^j at he
      have hh := pow_inj_mod.mp he
      rwa [Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hj] at hh
  have hv : v ∈ (Finset.range (orderOf u)).image (fun i => u^i) := by simp [hfull]
  obtain ⟨i,hi,he⟩ := Finset.mem_image.mp hv
  have hop : 0 < orderOf u := by rw [hor]; positivity
  replace hi := Finset.mem_range.mp hi
  obtain ⟨e,hl,hb,heq⟩ : ∃ e : ℕ, 1 ≤ e ∧ e ≤ orderOf u ∧ u^e = v := by
    by_cases hz : i = 0
    · subst i; exact ⟨_,hop,le_rfl,by rw [pow_orderOf_eq_one, ← he,pow_zero]⟩
    exact ⟨i,by omega,hi.le,he⟩
  refine ⟨e,hl,hb.trans_eq hor,?_⟩
  rw [← ZMod.natCast_eq_natCast_iff]
  push_cast
  rw [← hu, ← Units.val_pow_eq_pow_val, heq]
  exact ZMod.coe_unitOfCoprime _ _

theorem sparse_tests (j N : ℕ) (s : Finset ℕ)
    (hs : ∀ m ∈ s, m ≤ N ∧ ∃ t : ℕ, m ≤ 2^(3^(t+2)) ∧ m % 3^(t+1) ≤ 1) :
    s.card ≤ 2^(3^j)+1+2*(N/3^j+1) := by
  let B := 2^(3^j)
  let A := s.filter (fun m => B < m)
  have rem (m : ℕ) (hm : m ∈ A) : m % 3^j ≤ 1 := by
    obtain ⟨hs',hlt⟩ := Finset.mem_filter.mp hm
    obtain ⟨_,t,hb,hr⟩ := hs m hs'
    have hle : j ≤ t+1 := by
      by_contra hn
      have hh : 2^(3^(t+2)) ≤ B :=
        Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide) (by omega))
      omega
    rw [← Nat.mod_mod_of_dvd m (pow_dvd_pow 3 hle)]
    exact le_trans (Nat.mod_le _ _) hr
  have hc : A.card ≤ 2*(N/3^j+1) := by
    let enc : ℕ → ℕ := fun m => 2*(m/3^j)+m%3^j
    have hi : Set.InjOn enc (A : Set ℕ) := by
      intro x hx y hy he
      have h₁ := rem x hx
      have h₂ := rem y hy
      unfold enc at he
      have hq : x/3^j = y/3^j := by omega
      have hr : x%3^j = y%3^j := by omega
      calc
        x = _ := (Nat.div_add_mod x (3^j)).symm
        _ = y := by rw [hq,hr,Nat.div_add_mod]
    have hsub : A.image enc ⊆ Finset.range (2*(N/3^j+1)) := by
      intro u hu
      obtain ⟨m,hm,rfl⟩ := Finset.mem_image.mp hu
      have hq : m/3^j ≤ N/3^j := Nat.div_le_div_right (hs m (Finset.mem_filter.mp hm).1).1
      have hr := rem m hm
      rw [Finset.mem_range]
      unfold enc
      omega
    simpa only [Finset.card_image_of_injOn hi, Finset.card_range] using Finset.card_le_card hsub
  have hsub : s ⊆ Finset.range (B+1) ∪ A := by
    intro m hm
    by_cases h : B < m
    · exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨hm,h⟩))
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_range.mpr (by omega)))
  have hb := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  rw [Finset.card_range] at hb
  exact hb.trans (Nat.add_le_add_left hc _)

lemma band (n : ℕ) (hn : 8 < n) :
    ∃ t : ℕ, 2^(3^(t+1)) < n ∧ n ≤ 2^(3^(t+2)) := by
  have hex : ∃ t : ℕ, n ≤ 2^(3^(t+2)) := by
    refine ⟨n,(Nat.lt_two_pow_self (n := n)).le.trans ?_⟩
    exact Nat.pow_le_pow_right (by decide)
      ((Nat.lt_two_pow_self (n := n)).le.trans ((Nat.pow_le_pow_left (by decide : 2 ≤ 3) n).trans
        (Nat.pow_le_pow_right (by decide) (by omega))))
  refine ⟨Nat.find hex,?_,Nat.find_spec hex⟩
  by_cases hz : Nat.find hex = 0
  · rw [hz]; exact hn
  · have hh := Nat.find_min hex (show Nat.find hex - 1 < Nat.find hex by omega)
    rw [show Nat.find hex - 1 + 2 = Nat.find hex + 1 by omega] at hh
    exact lt_of_not_ge hh

theorem main : H1 → H2 → type_of% @Erdos11.erdos_11.variants.two_pow_two := by
  intro h₀ h₁ n ho hn
  by_cases small : n ≤ 8
  · have hor : n%2=1 := Nat.odd_iff.mp ho
    rcases (show n=3 ∨ n=5 ∨ n=7 by omega) with rfl|rfl|rfl
    · exact ⟨1,0,0,squarefree_one,by decide⟩
    · exact ⟨1,1,1,squarefree_one,by decide⟩
    · exact ⟨1,1,2,squarefree_one,by decide⟩
  obtain ⟨t,hl,hh⟩ := band n (by omega)
  obtain ⟨r,hr,hunit⟩ : ∃ r : ℕ, r ≤ 1 ∧ ¬3 ∣ n-r := by
    by_cases h : 3 ∣ n
    · exact ⟨1,by decide,by omega⟩
    · exact ⟨0,by decide,by simpa⟩
  obtain ⟨e,he,hb,hres⟩ := unit_shift t (n-r) hunit
  have htwo : 2*2^e < n := by
    rw [← pow_succ']
    apply lt_of_le_of_lt _ hl
    apply Nat.pow_le_pow_right (by decide)
    rw [pow_succ]
    have hpos : 0 < 3^t := by positivity
    omega
  let m := n-2^e
  have hm : 1 < m := by
    unfold m
    have : 0 < 2^e := by positivity
    omega
  have hm' : Odd m := by
    have hdiv : 2 ∣ 2^e := dvd_pow_self 2 (by omega)
    rw [Nat.odd_iff] at ho ⊢
    unfold m
    omega
  have hr' : m % 3^(t+1) = r := by
    have hd := (Nat.modEq_iff_dvd' (show 2^e ≤ n-r by omega)).mp hres
    have hd' : 3^(t+1) ∣ m-r := by
      unfold m
      rwa [Nat.sub_right_comm]
    have hmod := (Nat.modEq_iff_dvd' (show r ≤ m by omega)).mpr hd'
    have hlt : r < 3^(t+1) := by
      rw [pow_succ]
      have : 0 < 3^t := by positivity
      omega
    exact Eq.trans hmod.symm (Nat.mod_eq_of_lt hlt)
  have hsmall : m ≤ 2^(3^(t+2)) := (Nat.sub_le _ _).trans hh
  have hex : ∃ k l : ℕ, Squarefree k ∧ m = k + 2^l := by
    rcases (show r=0 ∨ r=1 by omega) with rfl|rfl
    · exact h₀ t m hm' hm hsmall hr'
    · exact h₁ t m hm' hm hsmall hr'
  obtain ⟨k,l,hk,heq⟩ := hex
  exact ⟨k,l,e,hk,by unfold m at heq; omega⟩

end OMA.R_Erdos11_erdos_11_variants_two_pow_two_R2
