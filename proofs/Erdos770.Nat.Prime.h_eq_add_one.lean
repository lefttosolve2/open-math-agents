import FormalConjectures.ErdosProblems.«770»

/-! A prime dividing the gcd cannot occur inside the tested interval: its
residue would have a positive power equal to one. Use the same equivalence
between divisibility and a root over the residue field for the converse bound.
The root-counting argument follows the merged Lean proof, blob
b02866715e5510a98366e12f262207c2677a6aee. -/

open Finset

theorem OMA.solution : type_of% @Erdos770.Nat.Prime.h_eq_add_one := by
  intro n hn
  have pow_iff {q i : ℕ} (hi : 0 < i) : q ∣ i ^ n - 1 ↔ (i : ZMod q) ^ n = 1 := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub (Nat.one_le_pow _ _ hi)]
    simp [sub_eq_zero]
  have roots {q : ℕ} [Fact q.Prime] (hq : n + 1 < q)
      (h : ∀ i ∈ Icc 1 (n + 1), ((i : ℕ) : ZMod q) ^ n = 1) : False := by
    have hinj : Set.InjOn (fun i : ℕ => (i : ZMod q)) (Icc 1 (n + 1) : Finset ℕ) :=
      fun a ha b hb hab => by
        simp only [coe_Icc, Set.mem_Icc] at ha hb
        have := (ZMod.natCast_eq_natCast_iff' a b q).mp hab
        rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
    have hsub : (Icc 1 (n + 1)).image (fun i : ℕ => (i : ZMod q)) ⊆
        (Polynomial.nthRoots n (1 : ZMod q)).toFinset := fun _ hx => by
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
      exact Multiset.mem_toFinset.mpr ((Polynomial.mem_nthRoots (by omega)).mpr (h i hi))
    have h1 := card_le_card hsub
    rw [card_image_of_injOn hinj, Nat.card_Icc] at h1
    have h2 := (Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots n (1 : ZMod q))
    omega
  have pgt {q k : ℕ} (hq : q.Prime) (h : ∀ i ∈ Icc 2 k, q ∣ i ^ n - 1) : k < q := by
    have : Fact q.Prime := ⟨hq⟩
    by_contra! hk
    have := (pow_iff hq.pos).1 (h q (mem_Icc.mpr ⟨hq.two_le, hk⟩))
    simp [show n ≠ 0 by omega] at this
  have gcd_one {k : ℕ} (hk : n ≤ k) (hcomp : k = n → ¬(n + 1).Prime) :
      ((Icc 2 k).image fun i => i ^ n - 1).gcd id = 1 := by
    rw [Nat.eq_one_iff_not_exists_prime_dvd]
    intro q hq hd
    have hall : ∀ i ∈ Icc 2 k, q ∣ i ^ n - 1 := fun i hi =>
      hd.trans (Finset.gcd_dvd (f := id) (mem_image_of_mem _ hi))
    have hlt := pgt hq hall
    have : Fact q.Prime := ⟨hq⟩
    have hqgt : n + 1 < q := by
      rcases Nat.eq_or_lt_of_le hk with rfl | hgt
      · have hne : q ≠ n + 1 := fun e => hcomp rfl (e ▸ hq)
        omega
      · omega
    refine roots hqgt fun i hi => ?_
    rw [mem_Icc] at hi
    rcases Nat.eq_or_lt_of_le hi.1 with rfl | h1
    · simp
    by_cases hik : i ≤ k
    · exact (pow_iff (by omega)).1 (hall i (mem_Icc.mpr ⟨by omega, hik⟩))
    · have hkn : k = n := by omega
      obtain ⟨a, ⟨b, hab⟩, ha2, halt⟩ := Nat.exists_dvd_of_not_prime2 (by omega) (hcomp hkn)
      have hb2 : 2 ≤ b := by rcases b with _ | _ | b <;> simp at hab ⊢ <;> omega
      rw [show i = a * b by omega, Nat.cast_mul, mul_pow,
        (pow_iff (by omega)).1 (hall a (mem_Icc.mpr ⟨ha2, by omega⟩)),
        (pow_iff (by omega)).1 (hall b (mem_Icc.mpr ⟨hb2, by nlinarith⟩)), one_mul]
  have upper {k : ℕ} (hk : 2 < k) (hG : ((Icc 2 k).image fun i => i ^ n - 1).gcd id = 1) :
      Erdos770.h n ≤ k := by
    apply sInf_le
    exact ⟨by exact_mod_cast hk, by simpa using hG⟩
  constructor
  · intro he
    by_contra hnp
    have h := upper hn (gcd_one le_rfl fun _ => hnp)
    rw [he] at h
    exact (not_le_of_gt (by exact_mod_cast Nat.lt_succ_self n)) h
  · intro hp
    have : Fact (n + 1).Prime := ⟨hp⟩
    refine le_antisymm (upper (k := n + 1) (by omega) (gcd_one (by omega) (by omega))) ?_
    refine le_sInf fun m ⟨_, hm⟩ => ?_
    cases m with
    | top => exact le_top
    | coe k =>
      by_contra! h
      have hk : k < n + 1 := by exact_mod_cast h
      have hd : n + 1 ∣ ((Icc 2 k).image fun i => i ^ n - 1).gcd id := dvd_gcd fun b hb => by
        obtain ⟨i, hi, rfl⟩ := mem_image.mp hb
        rw [mem_Icc] at hi
        refine (pow_iff (by omega)).2 ?_
        have hi0 : (i : ZMod (n + 1)) ≠ 0 := fun hz => by
          have := Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff _ _).1 hz)
          omega
        simpa using ZMod.pow_card_sub_one_eq_one hi0
      rw [ENat.toNat_natCast] at hm
      rw [hm] at hd
      have := Nat.dvd_one.mp hd
      omega
