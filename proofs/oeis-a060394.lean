import OMAStatements.S_oeis_a060394
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-!
# Proof of oeis-a060394

Proves `∀ n : ℕ, 1 ≤ n → ∃! k : ℕ, isTerm n k`.
For `p = 2`, `m = 0` works via `k = 1`. For an odd prime `p`, we choose quadratic
nonresidues `1 - 4 * a_q` modulo every odd prime `q < p` and `a_2 = 1`, then combine
these congruences with `m ≡ 0 [MOD p]` via `Nat.chineseRemainder` over the prime list
so `k = 0` realizes `p` and no prime `q < p` divides any `k^2 + k + m`. Well-ordering
of `ℕ` then yields the unique minimal `m` and minimal `k`.
-/

namespace OMA.Proof.oeis_a060394

open OMA.S_oeis_a060394

private lemma exists_nonsquare_zmod {q : ℕ} (hq : q.Prime) (hq2 : 2 < q) :
    ∃ c : ZMod q, ∀ x : ZMod q, x ^ 2 ≠ c := by
  have : Fact q.Prime := ⟨hq⟩
  by_contra h
  push Not at h
  have hsurj : Function.Surjective (fun x : ZMod q => x ^ 2) := h
  have hinj : Function.Injective (fun x : ZMod q => x ^ 2) :=
    Finite.injective_iff_surjective.mpr hsurj
  have heq : (1 : ZMod q) ^ 2 = (-1 : ZMod q) ^ 2 := by ring
  have h1 : (1 : ZMod q) = (-1 : ZMod q) := hinj heq
  have h2 : (2 : ZMod q) = 0 := by linear_combination h1
  have hdvd : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp (by simpa using h2)
  have hle : q ≤ 2 := Nat.le_of_dvd (by decide) hdvd
  omega

private lemma coprime_of_prime_not_mem {q : ℕ} (hq : q.Prime) :
    ∀ ps : List ℕ, (∀ r ∈ ps, r.Prime) → q ∉ ps → Nat.Coprime q ps.prod := by
  intro ps hpr hnm
  induction ps with
  | nil => simp
  | cons r rs ih =>
    simp only [List.mem_cons, not_or] at hnm
    have hr : r.Prime := hpr r List.mem_cons_self
    have hqr : Nat.Coprime q r := (hq.coprime_iff_not_dvd).mpr fun hd => by
      rcases hr.eq_one_or_self_of_dvd q hd with h1 | hs
      · exact hq.ne_one h1
      · exact hnm.1 hs
    rw [List.prod_cons]
    exact hqr.mul_right (ih (fun x hx => hpr x (List.mem_cons_of_mem _ hx)) hnm.2)

private lemma list_prod_pos : ∀ ps : List ℕ, (∀ r ∈ ps, r.Prime) → 0 < ps.prod := by
  intro ps hpr
  induction ps with
  | nil => simp
  | cons r rs ih =>
    rw [List.prod_cons]
    exact Nat.mul_pos (hpr r List.mem_cons_self).pos
      (ih fun x hx => hpr x (List.mem_cons_of_mem _ hx))

private lemma exists_crt_list :
    ∀ (ps : List ℕ) (_ : ∀ r ∈ ps, r.Prime) (_ : ps.Nodup) (f : ℕ → ℕ),
      ∃ m : ℕ, 0 < m ∧ ∀ r ∈ ps, m ≡ f r [MOD r] := by
  intro ps
  induction ps with
  | nil =>
    intro _ _ _
    exact ⟨1, one_pos, fun r hr => by cases hr⟩
  | cons q rs ih =>
    intro hpr hnd f
    rw [List.nodup_cons] at hnd
    have hpr_rs : ∀ r ∈ rs, r.Prime := fun r hr => hpr r (List.mem_cons_of_mem _ hr)
    obtain ⟨m0, _, hm0⟩ := ih hpr_rs hnd.2 f
    have hq : q.Prime := hpr q List.mem_cons_self
    have hcop : Nat.Coprime q rs.prod := coprime_of_prime_not_mem hq rs hpr_rs hnd.1
    obtain ⟨m1, hm1q, hm1M⟩ := Nat.chineseRemainder hcop (f q) m0
    have hMpos : 0 < rs.prod := list_prod_pos rs hpr_rs
    have hqMpos : 0 < q * rs.prod := Nat.mul_pos hq.pos hMpos
    refine ⟨m1 + q * rs.prod, by omega, ?_⟩
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hrs
    · have hmod : m1 + r * rs.prod ≡ m1 [MOD r] := by
        change (m1 + r * rs.prod) % r = m1 % r
        rw [Nat.add_mul_mod_self_left]
      exact hmod.trans hm1q
    · obtain ⟨t, ht⟩ := List.dvd_prod hrs
      have hmod1 : m1 + q * rs.prod ≡ m1 [MOD r] := by
        change (m1 + q * rs.prod) % r = m1 % r
        rw [ht, show q * (r * t) = r * (q * t) by ring, Nat.add_mul_mod_self_left]
      exact hmod1.trans ((hm1M.of_dvd ⟨t, ht⟩).trans (hm0 r hrs))

private lemma exists_hasLeastPrimeDivisor {p : ℕ} (hp : p.Prime) :
    ∃ m : ℕ, hasLeastPrimeDivisor m p := by
  rcases eq_or_lt_of_le hp.two_le with rfl | hp2
  · refine ⟨0, ⟨hp, ⟨1, by decide, by decide⟩⟩, ?_⟩
    rintro q ⟨hq, _⟩
    exact hq.two_le
  · classical
    let below := (List.range p).filter Nat.Prime
    let ps : List ℕ := p :: below
    have hpr : ∀ r ∈ ps, r.Prime := by
      intro r hr
      rcases List.mem_cons.mp hr with rfl | hb
      · exact hp
      · simpa using (List.mem_filter.mp hb).2
    have hnd : ps.Nodup := by
      rw [List.nodup_cons]
      refine ⟨?_, List.Nodup.filter _ List.nodup_range⟩
      intro hmem
      have hlt : p < p := List.mem_range.mp (List.mem_filter.mp hmem).1
      omega
    let f : ℕ → ℕ := fun q =>
      if q = p then 0
      else if q = 2 then 1
      else if hq : q.Prime ∧ 2 < q then
        let c := Classical.choose (exists_nonsquare_zmod hq.1 hq.2)
        ((1 - c) * (4 : ZMod q)⁻¹).val
      else 0
    obtain ⟨m, hmpos, hm⟩ := exists_crt_list ps hpr hnd f
    have hmp_mod : m % p = 0 := by
      have h1 := hm p List.mem_cons_self
      simpa [f, Nat.ModEq] using h1
    have hmp_dvd : p ∣ m := Nat.dvd_of_mod_eq_zero hmp_mod
    refine ⟨m, ⟨hp, ⟨0, by simpa using hmpos, by simpa using hmp_dvd⟩⟩, ?_⟩
    rintro q ⟨hq, k, _, hqdvd⟩
    by_contra hlt
    have hqp : q < p := lt_of_not_ge hlt
    have hq_mem : q ∈ ps := List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨List.mem_range.mpr hqp, by simpa using hq⟩)
    have hmq := hm q hq_mem
    rcases eq_or_lt_of_le hq.two_le with rfl | hq2
    · have hm2 : m % 2 = 1 := by
        have h2p : (2 : ℕ) ≠ p := by omega
        simpa [f, h2p, Nat.ModEq] using hmq
      have hkk : (k ^ 2 + k) % 2 = 0 := by
        rcases Nat.mod_two_eq_zero_or_one k with hk2 | hk2 <;>
          simp [Nat.add_mod, Nat.pow_two, Nat.mul_mod, hk2]
      have hmod2 : (k ^ 2 + k + m) % 2 = 1 := by omega
      have : (k ^ 2 + k + m) % 2 = 0 := Nat.mod_eq_zero_of_dvd hqdvd
      omega
    · have : Fact q.Prime := ⟨hq⟩
      have hqp_ne : q ≠ p := hqp.ne
      have hq2_ne : q ≠ 2 := by omega
      have hf_eq : f q = ((1 - Classical.choose (exists_nonsquare_zmod hq hq2)) * (4 : ZMod q)⁻¹).val := by
        simp [f, hqp_ne, hq2_ne, hq, hq2]
      have hmz : (m : ZMod q) = (1 - Classical.choose (exists_nonsquare_zmod hq hq2)) * (4 : ZMod q)⁻¹ := by
        have hcast : (m : ZMod q) = ((f q : ℕ) : ZMod q) := (ZMod.natCast_eq_natCast_iff m (f q) q).mpr hmq
        rw [hcast, hf_eq, ZMod.natCast_zmod_val]
      have hzero : ((k ^ 2 + k + m : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ q).mpr hqdvd
      have h4ne : (4 : ZMod q) ≠ 0 := by
        intro h4
        have hd4 : q ∣ 4 := (ZMod.natCast_eq_zero_iff 4 q).mp (by simpa using h4)
        have hd2 : q ∣ 2 * 2 := by simpa using hd4
        rcases hq.dvd_mul.mp hd2 with hd | hd <;> have hle := Nat.le_of_dvd (by decide) hd <;> omega
      have hsq : ((2 * (k : ZMod q) + 1)) ^ 2 = Classical.choose (exists_nonsquare_zmod hq hq2) := by
        calc
          (2 * (k : ZMod q) + 1) ^ 2
              = 4 * ((k : ZMod q) ^ 2 + (k : ZMod q) + (m : ZMod q)) + (1 - 4 * (m : ZMod q)) := by ring
          _ = 4 * 0 + (1 - (4 * (4 : ZMod q)⁻¹) * (1 - Classical.choose (exists_nonsquare_zmod hq hq2))) := by
                push_cast at hzero
                rw [hzero, hmz]
                ring
          _ = Classical.choose (exists_nonsquare_zmod hq hq2) := by
                rw [mul_inv_cancel₀ h4ne]
                ring
      exact (Classical.choose_spec (exists_nonsquare_zmod hq hq2)) (2 * (k : ZMod q) + 1) hsq

end OMA.Proof.oeis_a060394

open OMA.Proof.oeis_a060394 in
theorem OMA.solution : type_of% @OMA.S_oeis_a060394.main := by
  classical
  intro n hn
  let p := Nat.nth Nat.Prime (n - 1)
  have hp : p.Prime := Nat.prime_nth_prime (n - 1)
  have hm_ne : ∃ a : ℕ, OMA.S_oeis_a060394.hasLeastPrimeDivisor a p :=
    exists_hasLeastPrimeDivisor hp
  let m := Nat.find hm_ne
  have hm1 : OMA.S_oeis_a060394.hasLeastPrimeDivisor m p := Nat.find_spec hm_ne
  have hm2 : ∀ a : ℕ, OMA.S_oeis_a060394.hasLeastPrimeDivisor a p → m ≤ a :=
    fun a ha => Nat.find_min' hm_ne ha
  have hk_ne : ∃ j : ℕ, OMA.S_oeis_a060394.realizesDivisor m p j := hm1.1.2
  let k := Nat.find hk_ne
  refine ⟨k, ⟨m, ⟨hm1, hm2⟩, Nat.find_spec hk_ne, fun j hj => Nat.find_min' hk_ne hj⟩, ?_⟩
  rintro k' ⟨m', hm', hk'⟩
  have hm_eq : m' = m := hm'.unique ⟨hm1, hm2⟩
  subst hm_eq
  exact hk'.unique ⟨Nat.find_spec hk_ne, fun j hj => Nat.find_min' hk_ne hj⟩
