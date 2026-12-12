import OMAStatements.S_mo_179424

open Polynomial OMA.S_mo_179424

private lemma boundFibers {ι τ : Type*} [DecidableEq τ] (s : Finset ι) (t : Finset τ)
    (f : ι → τ) (h : (s : Set ι).MapsTo f t) (a : ℕ)
    (hf : ∀ z ∈ t, (s.filter fun x => f x = z).card ≤ a) : s.card ≤ t.card * a := by
  calc
    _ = ∑ z ∈ t, (s.filter fun x => f x = z).card := Finset.card_eq_sum_card_fiberwise h
    _ ≤ ∑ _ ∈ t, a := Finset.sum_le_sum hf
    _ = _ := by simp

theorem OMA.solution : type_of% @OMA.S_mo_179424.main := by
  classical
  intro n k hk hkn
  constructor
  · intro S hS
    have hmap : (S : Set (ℕ × ℕ)).MapsTo Prod.snd (Finset.range (n + 1)) := by
      intro z hz
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (hS.1 z hz).2)
    have hrow : ∀ j ∈ Finset.range (n + 1), (S.filter fun z => z.2 = j).card ≤ k := by
      intro j _
      have h := hS.2 0 1 (j : ℤ) (by decide)
      have hf : S.filter (onLine 0 1 (j : ℤ)) = S.filter (fun z => z.2 = j) := by
        ext z
        simp [onLine]
      rwa [hf] at h
    simpa using boundFibers S (Finset.range (n + 1)) Prod.snd hmap k hrow
  · have hn : n / 2 ≠ 0 := by omega
    obtain ⟨p, hp, hnp, hpn⟩ := Nat.exists_prime_lt_and_le_two_mul (n / 2) hn
    let : Fact p.Prime := ⟨hp⟩
    let m := k / 2
    have hm : m < p := by dsimp [m]; omega
    let f : ZMod p × Fin m ↪ ℕ × ℕ :=
      ⟨fun z => (z.1.val, (z.1 ^ 2 + (z.2.val : ZMod p)).val), by
        intro x y hxy
        have h1 := congrArg Prod.fst hxy
        have h2 := congrArg Prod.snd hxy
        change x.1.val = y.1.val at h1
        change (x.1 ^ 2 + (x.2.val : ZMod p)).val =
          (y.1 ^ 2 + (y.2.val : ZMod p)).val at h2
        have he : x.1 = y.1 := by simpa using congrArg (fun j : ℕ => (j : ZMod p)) h1
        have hs : x.1 ^ 2 + (x.2.val : ZMod p) = y.1 ^ 2 + (y.2.val : ZMod p) := by
          simpa using congrArg (fun j : ℕ => (j : ZMod p)) h2
        rw [he, add_right_inj] at hs
        have hf : x.2 = y.2 := Fin.ext (by
          have hh := congrArg ZMod.val hs
          simpa [ZMod.val_natCast_of_lt (x.2.isLt.trans hm),
            ZMod.val_natCast_of_lt (y.2.isLt.trans hm)] using hh)
        exact Prod.ext he hf⟩
    let S := Finset.univ.map f
    refine ⟨S, ⟨?_, ?_⟩, ?_⟩
    · intro z hz
      obtain ⟨x, _, rfl⟩ := Finset.mem_map.mp hz
      change x.1.val ≤ n ∧ (x.1 ^ 2 + (x.2.val : ZMod p)).val ≤ n
      exact ⟨by have := ZMod.val_lt x.1; omega,
        by have := ZMod.val_lt (x.1 ^ 2 + (x.2.val : ZMod p)); omega⟩
    · intro a b c hc
      have hnon : ¬ ((a : ZMod p) = 0 ∧ (b : ZMod p) = 0) := by
        rintro ⟨ha, hb⟩
        have hpa := Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd a p).mp ha)
        have hpb := Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd b p).mp hb)
        exact hp.not_dvd_one (hc.gcd_eq_one ▸ Nat.dvd_gcd hpa hpb)
      change ((Finset.univ.map f).filter (onLine a b c)).card ≤ k
      rw [Finset.filter_map, Finset.card_map]
      let s : Finset (ZMod p × Fin m) := Finset.univ.filter (fun z => onLine a b c (f z))
      have hs : s.card ≤ (Finset.univ : Finset (Fin m)).card * 2 := by
        apply boundFibers s Finset.univ Prod.snd (fun _ _ => Finset.mem_univ _) 2
        intro j _
        let P : (ZMod p)[X] :=
          monomial 2 (b : ZMod p) + monomial 1 (a : ZMod p) +
            C ((b : ZMod p) * (j.val : ZMod p) - (c : ZMod p))
        have hP : P ≠ 0 := by
          intro hz
          have ha := congrArg (fun q : (ZMod p)[X] => q.coeff 1) hz
          have hb := congrArg (fun q : (ZMod p)[X] => q.coeff 2) hz
          simp only [P, coeff_add, coeff_monomial, coeff_C, coeff_zero] at ha hb
          norm_num at ha hb
          exact hnon ⟨ha, hb⟩
        have hdeg : P.natDegree ≤ 2 := by
          apply natDegree_le_iff_coeff_eq_zero.mpr
          intro i hi
          simp only [P, coeff_add, coeff_monomial, coeff_C]
          simp [show i ≠ 0 by omega, show 1 ≠ i by omega, show 2 ≠ i by omega]
        have hfib : ((s.filter fun x => x.2 = j).card) ≤ P.roots.toFinset.card := by
          apply Finset.card_le_card_of_injOn Prod.fst
          · intro z hz
            obtain ⟨hzs, rfl⟩ := Finset.mem_filter.mp hz
            have hl : a * ((f z).1 : ℤ) + b * ((f z).2 : ℤ) = c :=
              (Finset.mem_filter.mp (show z ∈ Finset.univ.filter
                (fun z => onLine a b c (f z)) from hzs)).2
            have hmod := congrArg (fun i : ℤ => (i : ZMod p)) hl
            change ((a * (z.1.val : ℤ) +
              b * ((z.1 ^ 2 + (z.2.val : ZMod p)).val : ℤ) : ℤ) : ZMod p) =
                (c : ZMod p) at hmod
            simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val] at hmod
            change z.1 ∈ P.roots.toFinset
            rw [Multiset.mem_toFinset, mem_roots hP, IsRoot]
            simp [P, eval_monomial]
            linear_combination hmod
          · intro x hx y hy hxy
            exact Prod.ext hxy ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm)
        exact hfib.trans ((Multiset.toFinset_card_le P.roots).trans ((card_roots' P).trans hdeg))
      change s.card ≤ k
      exact hs.trans (by simp [m]; omega)
    · rw [Finset.card_map, Finset.card_univ, Fintype.card_prod, ZMod.card, Fintype.card_fin]
      exact Nat.mul_le_mul_right (k / 2) (by omega)
