import OMAStatements.S_oeis_a338615

namespace OMA.A338615Aux
open Nat

theorem small (l n : ℕ) (hl : l.Prime) :
    ∃ y : ℕ, ¬ l ∣ y + 0 ∧ ¬ l ∣ y + 2 ∧ ¬ l ∣ y + 6 * n ∧ ¬ l ∣ y + (6 * n + 2) := by
  have h2 := hl.two_le
  by_cases e2 : l = 2
  · subst e2; exact ⟨1, by omega, by omega, by omega, by omega⟩
  by_cases e3 : l = 3
  · subst e3; exact ⟨2, by omega, by omega, by omega, by omega⟩
  have e4 : l ≠ 4 := by rintro rfl; exact absurd hl (by decide)
  have h5 : 5 ≤ l := by omega
  by_contra hc
  push Not at hc
  let f : ℕ → ℕ := fun y => if l ∣ y + 0 then 0 else if l ∣ y + 2 then 2 else
    if l ∣ y + 6 * n then 6 * n else 6 * n + 2
  have hf : ∀ y, l ∣ y + f y := by
    intro y
    simp only [f]
    split_ifs with a b c
    · exact a
    · exact b
    · exact c
    · exact hc y a b c
  have hcard : (({0, 2, 6 * n, 6 * n + 2} : Finset ℕ)).card < (Finset.range 5).card := by
    have := Finset.card_le_four (a := 0) (b := 2) (c := 6 * n) (d := 6 * n + 2)
    simp only [Finset.card_range]; omega
  obtain ⟨x, hx, y, hy, hxy, hfxy⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard
    (f := f) (by intro a _; simp only [f]; split_ifs <;> simp)
  simp only [Finset.mem_range] at hx hy
  have dx := hf x
  have dy := hf y
  rw [hfxy] at dx
  rcases lt_or_gt_of_ne hxy with h | h
  · have := Nat.dvd_sub dy dx
    have e : y + f y - (x + f y) = y - x := by omega
    rw [e] at this
    have := Nat.le_of_dvd (by omega) this
    omega
  · have := Nat.dvd_sub dx dy
    have e : x + f y - (y + f y) = x - y := by omega
    rw [e] at this
    have := Nat.le_of_dvd (by omega) this
    omega

theorem cnt_gap (a d : ℕ) (h : ∀ t < d, ¬ (a + t).Prime) :
    Nat.count Nat.Prime (a + d) = Nat.count Nat.Prime a := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [← add_assoc, Nat.count_succ, ih (fun t ht => h t (by omega)), if_neg (h d (by omega))]
    rfl

theorem cnt_prime (a : ℕ) (h : a.Prime) :
    Nat.count Nat.Prime (a + 1) = Nat.count Nat.Prime a + 1 := by
  rw [Nat.count_succ, if_pos h]


open OMA.S_oeis_a338615 in
theorem part1 (hD : Dickson) (n : ℕ) (hn : 1 ≤ n) :
    Set.Infinite {k : ℕ | P (k + 1) = P k + 2 ∧ P (k + 2) = P k + 6 * n ∧
        P (k + 3) = P k + 6 * n + 2} := by
  classical
  set I : Finset ℕ := (Finset.range (6 * n + 2)).filter (fun i => i ≠ 0 ∧ i ≠ 2 ∧ i ≠ 6 * n) with hI
  set l : ℕ → ℕ := fun i => Nat.nth Nat.Prime (6 * n + 3 + i) with hl
  have hlp : ∀ i, (l i).Prime := fun i => Nat.prime_nth_prime _
  have hlbig : ∀ i, 6 * n + 3 + i + 2 ≤ l i := fun i => Nat.add_two_le_nth_prime _
  have hlinj : ∀ i j, l i = l j → i = j := by
    intro i j h
    have := Nat.nth_injective Nat.infinite_setOfPred_prime h
    omega
  have hs : ∀ i ∈ I, l i ≠ 0 := fun i _ => (hlp i).ne_zero
  have pp : Set.Pairwise (I : Set ℕ) (Function.onFun Nat.Coprime l) := by
    intro i _ j _ hij
    exact (Nat.coprime_primes (hlp i) (hlp j)).2 (fun h => hij (hlinj i j h))
  set b : ℕ := (Nat.chineseRemainderOfFinset (fun i => l i - i) l I hs pp : ℕ) with hbdef
  have hb : ∀ i ∈ I, b ≡ l i - i [MOD l i] := (Nat.chineseRemainderOfFinset (fun i => l i - i) l I hs pp).2
  set M : ℕ := ∏ i ∈ I, l i with hMdef
  have hM : 0 < M := Finset.prod_pos (fun i _ => (hlp i).pos)
  have hlM : ∀ i ∈ I, l i ∣ M := fun i hi => Finset.dvd_prod_of_mem l hi
  have hmemI : ∀ i, i ∈ I ↔ i < 6 * n + 2 ∧ i ≠ 0 ∧ i ≠ 2 ∧ i ≠ 6 * n := by
    intro i; simp [hI]
  -- l i divides b + i
  have hbi : ∀ i ∈ I, l i ∣ b + i := by
    intro i hi
    have h1 := (hb i hi).add_right i
    have hlt : i < l i := by have := hlbig i; omega
    rw [Nat.sub_add_cancel hlt.le] at h1
    exact (Nat.modEq_zero_iff_dvd).1 (h1.trans (Nat.modEq_zero_iff_dvd.2 dvd_rfl))
  have hdiv : ∀ i ∈ I, ∀ m, l i ∣ M * m + b + i := by
    intro i hi m
    rw [add_assoc]
    exact dvd_add (dvd_mul_of_dvd_left (hlM i hi) m) (hbi i hi)
  have hnd : ∀ i ∈ I, ∀ o, o ≤ 6 * n + 2 → o ≠ i → ¬ l i ∣ b + o := by
    intro i hi o ho hoi hd
    have h1 := hbi i hi
    have hlt := hlbig i
    have hi' := (hmemI i).1 hi
    rcases lt_or_gt_of_ne hoi with h | h
    · have := Nat.dvd_sub h1 hd
      have e : b + i - (b + o) = i - o := by omega
      rw [e] at this
      have := Nat.le_of_dvd (by omega) this
      omega
    · have := Nat.dvd_sub hd h1
      have e : b + o - (b + i) = o - i := by omega
      rw [e] at this
      have := Nat.le_of_dvd (by omega) this
      omega
  -- Dickson
  let off : Fin 4 → ℕ := ![0, 2, 6 * n, 6 * n + 2]
  have hoff : ∀ j, off j ≤ 6 * n + 2 := by intro j; fin_cases j <;> simp [off] <;> omega
  have hoffI : ∀ j, off j ∉ I := by
    intro j; rw [hmemI]; fin_cases j <;> simp [off] <;> omega
  have hadm : ∀ q : ℕ, q.Prime → ∃ x : ℤ,
      ¬ (q : ℤ) ∣ ∏ j, ((fun _ => (M : ℤ)) j * x + (fun j => ((b + off j : ℕ) : ℤ)) j) := by
    intro q hq
    have hqZ : Prime (q : ℤ) := Nat.prime_iff_prime_int.1 hq
    suffices h : ∃ x : ℤ, ∀ j, ¬ (q : ℤ) ∣ (M : ℤ) * x + ((b + off j : ℕ) : ℤ) by
      obtain ⟨x, hx⟩ := h
      refine ⟨x, fun hd => ?_⟩
      obtain ⟨j, _, hj⟩ := hqZ.dvd_finsetProd_iff _ |>.1 hd
      exact hx j hj
    by_cases hqM : q ∣ M
    · obtain ⟨i, hi, hqi⟩ := ((Nat.prime_iff.1 hq).dvd_finsetProd_iff _).1 hqM
      have hqe : q = l i := (Nat.prime_dvd_prime_iff_eq hq (hlp i)).1 hqi
      refine ⟨0, fun j hj => ?_⟩
      simp only [mul_zero, zero_add] at hj
      have hj' : q ∣ b + off j := Int.natCast_dvd_natCast.1 hj
      rw [hqe] at hj'
      exact hnd i hi (off j) (hoff j) (fun h => hoffI j (h ▸ hi)) hj'
    · obtain ⟨y, hy0, hy2, hy6, hy8⟩ := small q n hq
      have := Fact.mk hq
      have hM0 : (M : ZMod q) ≠ 0 := by
        rw [Ne, ZMod.natCast_eq_zero_iff]; exact hqM
      set z : ZMod q := ((y : ZMod q) - b) * (M : ZMod q)⁻¹ with hz
      refine ⟨(z.val : ℤ), fun j hj => ?_⟩
      have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).2 hj
      push_cast at h0
      rw [ZMod.natCast_val, ZMod.cast_id', id, hz] at h0
      have h1 : ((y + off j : ℕ) : ZMod q) = 0 := by
        rw [← h0]; push_cast; field_simp; ring
      rw [ZMod.natCast_eq_zero_iff] at h1
      fin_cases j
      · exact hy0 h1
      · exact hy2 h1
      · exact hy6 h1
      · exact hy8 h1
  have hS := hD 4 (fun _ => (M : ℤ)) (fun j => ((b + off j : ℕ) : ℤ))
    (fun _ => by exact_mod_cast hM) hadm
  set S := {m : ℕ | ∀ j, 0 < (fun _ => (M : ℤ)) j * m + (fun j => ((b + off j : ℕ) : ℤ)) j ∧
    ((fun _ => (M : ℤ)) j * m + (fun j => ((b + off j : ℕ) : ℤ)) j).natAbs.Prime} with hSdef
  have hprime : ∀ m ∈ S, ∀ j, (M * m + b + off j).Prime := by
    intro m hm j
    have := (hm j).2
    have e : ((M : ℤ) * m + ((b + off j : ℕ) : ℤ)) = ((M * m + b + off j : ℕ) : ℤ) := by push_cast; ring
    simp only [e, Int.natAbs_natCast] at this
    exact this
  have hcomp : ∀ m, 1 ≤ m → ∀ t ∈ I, ¬ (M * m + b + t).Prime := by
    intro m hm t ht hpr
    have hd := hdiv t ht m
    have hle : l t ≤ M := Nat.le_of_dvd hM (hlM t ht)
    have ht1 := ((hmemI t).1 ht).2.1
    have hMm : M ≤ M * m := Nat.le_mul_of_pos_right M hm
    have hlt : l t < M * m + b + t := by omega
    rcases hpr.eq_one_or_self_of_dvd _ hd with h | h
    · exact (hlp t).one_lt.ne' h
    · omega
  have hmem : ∀ t, t < 6 * n + 2 → t ≠ 0 → t ≠ 2 → t ≠ 6 * n → t ∈ I := fun t a b c d =>
    (hmemI t).2 ⟨a, b, c, d⟩
  let F : ℕ → ℕ := fun m => Nat.count Nat.Prime (M * m + b)
  refine Set.infinite_of_injOn_mapsTo (s := S \ {0}) (f := F) ?_ ?_ (hS.sdiff (Set.finite_singleton 0))
  · intro m1 hm1 m2 hm2 he
    have p1 := hprime m1 hm1.1 0
    have p2 := hprime m2 hm2.1 0
    simp only [off, Matrix.cons_val_zero, add_zero] at p1 p2
    have := congrArg (Nat.nth Nat.Prime) he
    simp only [F, Nat.nth_count p1, Nat.nth_count p2] at this
    have : M * m1 = M * m2 := by omega
    exact Nat.eq_of_mul_eq_mul_left hM this
  · intro m hm
    have hm1 : 1 ≤ m := by
      rcases hm with ⟨_, h⟩; simp only [Set.mem_singleton_iff] at h; omega
    have pr := hprime m hm.1
    have pr0 : (M * m + b).Prime := pr 0
    have pr1 : (M * m + b + 2).Prime := pr 1
    have pr2 : (M * m + b + 6 * n).Prime := pr 2
    have pr3 : (M * m + b + 6 * n + 2).Prime := by rw [add_assoc]; exact pr 3
    set p := M * m + b with hp
    have c1 : Nat.count Nat.Prime (p + 2) = F m + 1 := by
      have := cnt_gap (p + 1) 1 (fun t ht => by
        have : t = 0 := by omega
        subst this; exact hcomp m hm1 1 (hmem 1 (by omega) (by omega) (by omega) (by omega)))
      rw [show p + 2 = p + 1 + 1 by ring, this, cnt_prime p pr0]
    have c2 : Nat.count Nat.Prime (p + 6 * n) = F m + 2 := by
      have g := cnt_gap (p + 3) (6 * n - 3) (fun t ht => by
        have := hcomp m hm1 (3 + t) (hmem _ (by omega) (by omega) (by omega) (by omega))
        rwa [← add_assoc] at this)
      rw [show p + 6 * n = p + 3 + (6 * n - 3) by omega, g, show p + 3 = p + 2 + 1 by ring,
        cnt_prime _ pr1, c1]
    have c3 : Nat.count Nat.Prime (p + 6 * n + 2) = F m + 3 := by
      have := cnt_gap (p + 6 * n + 1) 1 (fun t ht => by
        have : t = 0 := by omega
        subst this
        have := hcomp m hm1 (6 * n + 1) (hmem _ (by omega) (by omega) (by omega) (by omega))
        rwa [← add_assoc] at this)
      rw [show p + 6 * n + 2 = p + 6 * n + 1 + 1 by ring, this, cnt_prime _ pr2, c2]
    refine ⟨?_, ?_, ?_⟩
    · show Nat.nth Nat.Prime (F m + 1) = Nat.nth Nat.Prime (F m) + 2
      rw [← c1, Nat.nth_count pr1, Nat.nth_count pr0]
    · show Nat.nth Nat.Prime (F m + 2) = Nat.nth Nat.Prime (F m) + 6 * n
      rw [← c2, Nat.nth_count pr2, Nat.nth_count pr0]
    · show Nat.nth Nat.Prime (F m + 3) = Nat.nth Nat.Prime (F m) + 6 * n + 2
      rw [← c3, Nat.nth_count pr3, Nat.nth_count pr0]

end OMA.A338615Aux

open OMA.S_oeis_a338615 in
theorem OMA.solution : type_of% @OMA.S_oeis_a338615.main := by
  intro hD n hn
  have h1 := OMA.A338615Aux.part1 hD n hn
  refine ⟨h1, ?_⟩
  obtain ⟨k, ⟨e1, e2, e3⟩, hk⟩ := h1.exists_gt (12 * n)
  have hPk : k + 2 ≤ P k := Nat.add_two_le_nth_prime k
  refine ⟨k, ?_, ?_⟩
  · rw [e1, e2, show (P k + 2) * (P k + 6 * n) = P k * (P k + 6 * n + 2) + 12 * n by ring,
      Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  · rw [e1, e2, e3, show (P k + 2) * (P k + 6 * n) = (P k + 6 * n + 2) * P k + 12 * n by ring,
      Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]

-- The statement statements/oeis-a338615.lean is now merged upstream; this proof was re-checked against it (tools/check.sh: accepted).
