import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R3_H2_R1_H1_R1_H2_R1

-- Step Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H2.R3.H2.R1.H1.R1.H2.R1.H1
-- Credit: @para1lel

/-! A finite order sieve for the binary component of the unitary divisor product. -/

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R3_H2_R1_H1_R1

/- Since q = 2z-1 is 1 modulo 32, two has a square root modulo q.
Applying the prime divisor criterion to this root gains one more factor of
2, so the earlier reduction's sieve for z = 1 modulo 32 applies again. -/
private lemma extra_bit {q a : ℕ} (hq : q.Prime) (hne : q ≠ 2) (ha : 16 ∣ a)
    (hd : q ∣ 2^a+1) : q % 64 = 1 := by
  have hm := congruence hq hne ha hd
  let : Fact q.Prime := ⟨hq⟩
  obtain ⟨x,hx⟩ := (ZMod.exists_sq_eq_two_iff hne).mpr (Or.inl (by omega))
  have hz : q ∣ x.val^(2*a)+1 := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    rw [Nat.cast_add,Nat.cast_pow,Nat.cast_one,ZMod.natCast_zmod_val,pow_mul,sq,← hx]
    exact_mod_cast (ZMod.natCast_eq_zero_iff _ _).mpr hd
  obtain ⟨k,hk⟩ := ha
  have pow : q ∣ (x.val^k)^(2^5)+1 := by
    rw [← pow_mul,show k * 2^5 = 2*a by omega]
    exact hz
  obtain ⟨j,hj⟩ := Nat.pow_pow_add_primeFactors_one_lt hq hne pow
  change q = j * 64 + 1 at hj
  omega

private def correct (w : ℕ × ℕ) :=
  0 < w.2 ∧ 2^(2*w.2) % (2*w.1-1) = 1 ∧
  ∀ p ∈ (2*w.2).primeFactors, 2^(2*w.2/p) % (2*w.1-1) ≠ 1

private instance (w : ℕ × ℕ) : Decidable (correct w) := by unfold correct; infer_instance

private def survivors : List (ℕ × ℕ) :=
  [(32257,16128),(33889,5648),(39937,19968),(43777,10944),(44257,22128),(44449,7408),
   (45697,7616),(47809,11952),(53857,26928),(55009,3056),(59809,9968),(60289,30144)]

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
/-- The second column is the half-order of two modulo 2z-1. -/
private lemma sieve {z a : ℕ} (hz : z.Prime) (hq : (2*z-1).Prime) (lo : 25000 ≤ z)
    (hi : z < 63473) (h3 : z % 3 = 1) (ha : 16 ∣ a) (h64 : a % 64 ≠ 32)
    (hd : 2*z-1 ∣ 2^a+1) : ∃ d, (z,d) ∈ survivors ∧ a % (2*d) = d := by
  have hm := extra_bit hq (by omega) ha hd
  have pairs := prime_pairs hz hq lo hi (by omega) h3
  have hne : z ≠ 57601 := by
    rintro rfl
    exact KoaOkano.ReciprocalSupplier.excluded_odd_sources (z := 57601) (by decide) a hd
  have keys := (List.mem_erase_of_ne hne).mpr pairs
  let rows : List (ℕ × ℕ) :=
    [(27361,190),(30529,15264),(32257,16128),(33889,5648),(34369,17184),
     (34849,8712),(35617,2968),(39937,19968),(41281,20640),(42337,588),
     (43777,10944),(44257,22128),(44449,7408),(45697,7616),(47137,11784),
     (47809,11952),(51169,12792),(53377,13344),(53569,6696),(53857,26928),
     (54721,1368),(55009,3056),(59617,1242),(59809,9968),(60289,30144),
     (60961,1270),(61729,7716)]
  change z ∈ rows.map Prod.fst at keys
  obtain ⟨⟨z,d⟩,mem,rfl⟩ := List.mem_map.mp keys
  have check : rows.all (fun w => decide (correct w)) = true := by decide +kernel
  have hw : correct (z,d) := of_decide_eq_true ((List.all_eq_true.mp check) (z,d) mem)
  obtain ⟨pos,per,test⟩ := hw
  have lock := locked_residue (z := 2*z-1) (a := a) (by omega) hd d (2*d) d
    ⟨pos,per,test,dvd_refl _,Nat.mod_eq_of_lt (by change 0 < d at pos; omega)⟩
  let ok := fun w : ℕ × ℕ => decide (16 ∣ w.2 ∧ w.2 % 64 ≠ 32)
  have valid : rows.filter ok = survivors := by decide +kernel
  refine ⟨d,?_,lock⟩
  rw [← valid]
  apply List.mem_filter.mpr
  refine ⟨mem,decide_eq_true ?_⟩
  change 16 ∣ d ∧ d % 64 ≠ 32
  have eq : a = d*(2*(a/(2*d))+1) := by
    conv => lhs; rw [← Nat.mod_add_div a (2*d),lock]
    ring
  have h16 : 16 ∣ d := by
    have cop : Nat.Coprime 16 (2*(a/(2*d))+1) := by
      rw [show 16 = 2^4 by decide]
      exact (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)).pow_left _
    exact cop.dvd_of_dvd_mul_right (eq ▸ ha)
  refine ⟨h16,fun he => h64 ?_⟩
  have hdiv : 64 ∣ 2*d := by omega
  have hcon : a ≡ d [MOD 2*d] := by
    change a % (2*d) = d % (2*d)
    rw [lock,Nat.mod_eq_of_lt (by change 0 < d at pos; omega)]
  exact (Nat.ModEq.of_dvd hdiv hcon).trans (show d ≡ 32 [MOD 64] from he)

/-- A multiple of k in the surviving residue class forces a new prime divisor. -/
private lemma force {a u d k : ℕ} (ha : a % u = d) (hk : k ∣ a) (p m : ℕ)
    (cert : u.Coprime k ∧ d*k % u = d ∧ 2*m ∣ u*k ∧ d*k % (2*m) = m ∧
      p ∣ 2^m+1) : p ∣ 2^a+1 := by
  obtain ⟨cop,hu,hm,hr,hp⟩ := cert
  have hpow : (2 : ZMod p)^m = -1 := by
    apply eq_neg_of_add_eq_zero_left
    exact_mod_cast (ZMod.natCast_eq_zero_iff _ _).mpr hp
  have h : a ≡ d*k [MOD u*k] := by
    apply (Nat.modEq_and_modEq_iff_modEq_mul cop).mp
    exact ⟨ha.trans hu.symm,(Nat.mod_eq_zero_of_dvd hk).trans
      (Nat.mod_eq_zero_of_dvd (dvd_mul_left k d)).symm⟩
  apply forced_factor (m := 2*m) (d := m) ⟨by rw [mul_comm,pow_mul,hpow]; norm_num,hpow⟩
  exact Eq.trans (Nat.ModEq.of_dvd hm h) hr

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R3_H2_R1_H1_R1_H2_R1.H1 := by
  intro z a S mem hz hq lo hi h3 ha h64 thin ban incl hd
  obtain ⟨d,hs,lock⟩ := sieve hz hq lo hi h3 ha h64 hd
  have bound (r : ℕ) (cert : r.Prime ∧ 19423 < r ∧ r < 126943 ∧ r ≠ 2*z-1 ∧
      r ≠ z ∧ r*z < 25000*(r+z+5)) (h : r ∣ 2^a+1) : False := by
    obtain ⟨pr,lb,ub,ne,ne',bad⟩ := cert
    exact bad.not_ge (pair_budget mem (incl r pr lb ub ne h) ne' hz.pos pr.pos thin)
  simp only [survivors,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at hs
  rcases hs with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|
    ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact (bound 101377 (by norm_num) (force lock (one_dvd _) 101377 2304 (by decide +kernel))).elim
  · exact (bound 65537 (by norm_num) (force lock (one_dvd _) 65537 16 (by decide +kernel))).elim
  · exact Or.inl ⟨rfl,lock,fun h => bound 61441 (by norm_num) (force lock h 61441 2560 (by decide +kernel))⟩
  · exact (ban 769 (by decide) (force lock (one_dvd _) 769 192 (by decide +kernel))).elim
  · exact (ban 193 (by decide) (force lock (one_dvd _) 193 48 (by decide +kernel))).elim
  · exact (bound 29633 (by norm_num) (force lock (one_dvd _) 29633 7408 (by decide +kernel))).elim
  · refine Or.inr ⟨rfl,lock,?_⟩
    intro k hk h
    simp only [mem_insert,mem_singleton] at hk
    rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact ban 769 (by decide) (force lock h 769 192 (by decide +kernel))
    · exact ban 3329 (by decide) (force lock h 3329 832 (by decide +kernel))
    · exact ban 11777 (by decide) (force lock h 11777 1472 (by decide +kernel))
    · exact ban 7937 (by decide) (force lock h 7937 1984 (by decide +kernel))
    · exact ban 14081 (by decide) (force lock h 14081 3520 (by decide +kernel))
    · exact bound 40193 (by norm_num) (force lock h 40193 10048 (by decide +kernel))
    · exact bound 46337 (by norm_num) (force lock h 46337 11584 (by decide +kernel))
  · exact (ban 193 (by decide) (force lock (one_dvd _) 193 48 (by decide +kernel))).elim
  · exact (ban 193 (by decide) (force lock (one_dvd _) 193 48 (by decide +kernel))).elim
  · have u := incl 61121 (by norm_num) (by decide) (by decide) (by decide)
      (force lock (one_dvd _) 61121 3056 (by decide +kernel))
    have v := incl 65537 (by norm_num) (by decide) (by decide) (by decide)
      (force lock (one_dvd _) 65537 16 (by decide +kernel))
    have sub : ({55009,61121,65537} : Finset ℕ) ⊆ S :=
      insert_subset mem (insert_subset u (singleton_subset_iff.mpr v))
    have h := (prod_le_prod_of_subset_of_one_le (f := fun t : ℕ => 1+5/(t:ℚ)) sub
      (fun _ _ => by positivity) (fun _ _ _ => le_add_of_nonneg_right (by positivity))).trans thin
    norm_num at h
  · exact (ban 449 (by decide) (force lock (one_dvd _) 449 112 (by decide +kernel))).elim
  · exact (ban 769 (by decide) (force lock (one_dvd _) 769 192 (by decide +kernel))).elim
