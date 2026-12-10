import OMAStatements.S_mo_430689

open OMA.S_mo_430689

namespace OMA.P_mo_430689

/-! ## Elementary Prime Number Theory (Constructive, Zero Choice) -/

private theorem prime_dvd_mul {p a b : Nat} (hp : IsPrimeNat p) (h : p ∣ a * b) :
    p ∣ a ∨ p ∣ b := by
  have hd : Nat.gcd p a ∣ p := Nat.gcd_dvd_left p a
  rcases hp.2 (Nat.gcd p a) hd with h1 | h2
  · right
    have hpb : p ∣ p * b := Nat.dvd_mul_right p b
    have hg : p ∣ Nat.gcd (p * b) (a * b) := Nat.dvd_gcd hpb h
    rw [Nat.gcd_mul_right, h1, Nat.one_mul] at hg
    exact hg
  · left
    rw [← h2]
    exact Nat.gcd_dvd_right p a

private theorem prime_dvd_pow {p D : Nat} (hp : IsPrimeNat p) :
    ∀ n : Nat, p ∣ D ^ n -> p ∣ D
  | 0, h => by
      have h1 : p ∣ 1 := h
      have hle : p ≤ 1 := Nat.le_of_dvd (by decide) h1
      have := hp.1
      omega
  | n + 1, h => by
      rw [Nat.pow_succ] at h
      rcases prime_dvd_mul hp h with h1 | h2
      · exact prime_dvd_pow hp n h1
      · exact h2

private def findDivAux (n : Nat) : Nat -> Nat -> Nat
  | _, 0 => n
  | k, fuel + 1 =>
      if k * k > n then n
      else if n % k = 0 then k
      else findDivAux n (k + 1) fuel

private theorem findDivAux_spec (n : Nat) (hn : 2 ≤ n) :
    ∀ (k fuel : Nat), 2 ≤ k -> k + fuel ≥ n ->
      (∀ d, 2 ≤ d -> d < k -> ¬ d ∣ n) ->
      let p := findDivAux n k fuel
      2 ≤ p ∧ p ∣ n ∧ (∀ d, 2 ≤ d -> d < p -> ¬ d ∣ n) := by
  intro k fuel
  induction fuel generalizing k with
  | zero =>
    intro hk hge hno
    dsimp only [findDivAux]
    refine ⟨by omega, Nat.dvd_refl n, fun d hd hlt => hno d hd (by omega)⟩
  | succ fuel ih =>
    intro hk hge hno
    dsimp only [findDivAux]
    split
    · rename_i hgt
      refine ⟨by omega, Nat.dvd_refl n, fun d hd hlt hdvd => ?_⟩
      rcases hdvd with ⟨q, hq⟩
      have hqk : q < k := by
        rcases Decidable.em (k ≤ q) with hqk' | hqk'
        · have h1 : k * k ≤ d * q := by
            have hdk : k ≤ d := by
              rcases Decidable.em (d < k) with hdk' | hdk'
              · exact False.elim (hno d hd hdk' ⟨q, hq⟩)
              · omega
            exact Nat.mul_le_mul hdk hqk'
          omega
        · omega
      have hq2 : 2 ≤ q := by
        cases q with
        | zero => omega
        | succ q' =>
          cases q' with
          | zero => omega
          | succ _ => omega
      exact hno q hq2 hqk ⟨d, by rw [Nat.mul_comm, ← hq]⟩
    · split
      · rename_i hmod
        exact ⟨hk, Nat.dvd_of_mod_eq_zero hmod, hno⟩
      · rename_i hmod
        apply ih (k + 1) (by omega) (by omega)
        intro d hd hlt hdvd
        rcases Decidable.em (d < k) with hdk | hdk
        · exact hno d hd hdk hdvd
        · have hdeq : d = k := by omega
          subst hdeq
          exact hmod (Nat.mod_eq_zero_of_dvd hdvd)

private theorem exists_prime_dvd {n : Nat} (hn : 2 ≤ n) :
    ∃ p : Nat, IsPrimeNat p ∧ p ∣ n := by
  have h := findDivAux_spec n hn 2 n (by decide) (by omega) (fun d hd hlt => by omega)
  refine ⟨findDivAux n 2 n, ⟨h.1, fun d hd => ?_⟩, h.2.1⟩
  have hd_pos : 0 < d := by
    cases d with
    | zero =>
      rcases hd with ⟨q, hq⟩
      rw [Nat.zero_mul] at hq
      omega
    | succ _ => exact Nat.succ_pos _
  have hd_le : d ≤ findDivAux n 2 n := Nat.le_of_dvd (by omega) hd
  rcases Decidable.em (d = 1) with hd1 | hd1
  · exact Or.inl hd1
  · rcases Decidable.em (d = findDivAux n 2 n) with hdeq | hdeq
    · exact Or.inr hdeq
    · exact False.elim (h.2.2 d (by omega) (by omega) (Nat.dvd_trans hd h.2.1))

private theorem dvd_pow_of_le {D a b : Nat} (h : a ≤ b) : D ^ a ∣ D ^ b := by
  refine ⟨D ^ (b - a), ?_⟩
  rw [← Nat.pow_add, Nat.add_sub_of_le h]

private theorem dvd_pow_self_of_prime_dvd (D : Nat) :
    ∀ (d : Nat), 1 ≤ d -> (∀ p, IsPrimeNat p -> p ∣ d -> p ∣ D) -> d ∣ D ^ d := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro hd1 hpr
    rcases Decidable.em (d = 1) with h1 | h1
    · subst h1
      exact Nat.one_dvd _
    · have hd2 : 2 ≤ d := by omega
      rcases exists_prime_dvd hd2 with ⟨p, hp, hpd⟩
      rcases hpd with ⟨q, hq⟩
      have hq_pos : 1 ≤ q := by
        cases q with
        | zero => omega
        | succ _ => omega
      have hq_lt : q < d := by
        have hp2 : 2 ≤ p := hp.1
        have : 2 * q ≤ p * q := Nat.mul_le_mul_right q hp2
        omega
      have hpD : p ∣ D := hpr p hp ⟨q, hq⟩
      have hqD : q ∣ D ^ q := ih q hq_lt hq_pos (fun r hr hrq =>
        hpr r hr (Nat.dvd_trans hrq ⟨p, by rw [Nat.mul_comm, ← hq]⟩))
      have hmul : p * q ∣ D * D ^ q := Nat.mul_dvd_mul hpD hqD
      rw [← hq, Nat.mul_comm D (D ^ q), ← Nat.pow_succ] at hmul
      have hle : q + 1 ≤ d := by
        have hp2 : 2 ≤ p := hp.1
        have : 2 * q ≤ p * q := Nat.mul_le_mul_right q hp2
        omega
      exact Nat.dvd_trans hmul (dvd_pow_of_le hle)

/-! ## Part 1: Equivalence of Weakly Frobenius Criteria and Pointed Rings -/

private theorem finSum_congr {n : Nat} {f g : Fin n -> Nat} (h : ∀ i, f i = g i) :
    finSum n f = finSum n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    dsimp only [finSum]
    rw [ih (fun i => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩), h ⟨n, Nat.lt_succ_self n⟩]

private theorem finSum_const_one : ∀ n : Nat, finSum n (fun _ => 1) = n
  | 0 => rfl
  | n + 1 => by
      dsimp only [finSum]
      rw [finSum_const_one n]

private theorem wf_characterizations (R : IntFusionRing) :
    (IsWeaklyFrobenius R ↔ SatisfiesPrimeRadical R) ∧
    (IsWeaklyFrobenius R ↔ SatisfiesBoundedWeakFrob R) ∧
    (IsFrobeniusType R -> IsWeaklyFrobenius R) ∧
    (IsPointed R -> totalFPdim R = R.rank ∧ IsFrobeniusType R) := by
  have h1 : IsWeaklyFrobenius R ↔ SatisfiesPrimeRadical R := by
    constructor
    · intro hwf i p hp hpd
      rcases hwf i with ⟨n, _, hdvd⟩
      exact prime_dvd_pow hp n (Nat.dvd_trans hpd hdvd)
    · intro hpr i
      exact ⟨R.fpdim i, R.fpdim_pos i,
        dvd_pow_self_of_prime_dvd (totalFPdim R) (R.fpdim i) (R.fpdim_pos i) (hpr i)⟩
  have h2 : IsWeaklyFrobenius R ↔ SatisfiesBoundedWeakFrob R := by
    constructor
    · intro hwf i
      exact dvd_pow_self_of_prime_dvd (totalFPdim R) (R.fpdim i) (R.fpdim_pos i)
        (h1.1 hwf i)
    · intro hb i
      exact ⟨R.fpdim i, R.fpdim_pos i, hb i⟩
  have h3 : IsFrobeniusType R -> IsWeaklyFrobenius R := by
    intro hf i
    refine ⟨1, Nat.le_refl 1, ?_⟩
    rw [Nat.pow_one]
    exact hf i
  have h4 : IsPointed R -> totalFPdim R = R.rank ∧ IsFrobeniusType R := by
    intro hp
    have htot : totalFPdim R = R.rank := by
      dsimp only [totalFPdim]
      rw [finSum_congr (fun i => by rw [hp i]), finSum_const_one]
    refine ⟨htot, fun i => ?_⟩
    rw [hp i]
    exact Nat.one_dvd _
  exact ⟨h1, h2, h3, h4⟩

/-! ## Part 2: Deligne Tensor Product of Integral Fusion Rings -/

private theorem finSum_add {n : Nat} (f g : Fin n -> Nat) :
    finSum n (fun i => f i + g i) = finSum n f + finSum n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    dsimp only [finSum]
    rw [ih]
    omega

private theorem finSum_mul_left {n : Nat} (c : Nat) (f : Fin n -> Nat) :
    finSum n (fun i => c * f i) = c * finSum n f := by
  induction n with
  | zero =>
    dsimp only [finSum]
    rw [Nat.mul_zero]
  | succ n ih =>
    dsimp only [finSum]
    rw [ih, Nat.mul_add]

private theorem finSum_mul_right {n : Nat} (f : Fin n -> Nat) (c : Nat) :
    finSum n (fun i => f i * c) = finSum n f * c := by
  induction n with
  | zero =>
    dsimp only [finSum]
    rw [Nat.zero_mul]
  | succ n ih =>
    dsimp only [finSum]
    rw [ih, Nat.add_mul]

private theorem finSum_add_split (a b : Nat) (f : Fin (a + b) -> Nat) :
    finSum (a + b) f =
      finSum a (fun i => f ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right a b)⟩) +
      finSum b (fun j => f ⟨a + j.val, Nat.add_lt_add_left j.isLt a⟩) := by
  induction b with
  | zero =>
    dsimp only [finSum]
    exact (Nat.add_zero _).symm
  | succ b ih =>
    change finSum (a + b) (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) +
      f ⟨a + b, Nat.lt_succ_self (a + b)⟩ = _
    rw [ih (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩), Nat.add_assoc]
    rfl

private theorem finSum_zero_eq {n : Nat} (hn : n = 0) (f : Fin n -> Nat) :
    finSum n f = 0 := by
  subst hn
  rfl

private theorem finSum_prod (r1 r2 : Nat) (f : Fin (r1 * r2) -> Nat) :
    finSum (r1 * r2) f = finSum r1 (fun i => finSum r2 (fun j => f (prodIdx i j))) := by
  induction r1 with
  | zero =>
    exact finSum_zero_eq (Nat.zero_mul r2) f
  | succ r1 ih =>
    have hmul : (r1 + 1) * r2 = r1 * r2 + r2 := by rw [Nat.add_mul, Nat.one_mul]
    let g : Fin (r1 * r2 + r2) -> Nat := fun x => f ⟨x.val, Nat.lt_of_lt_of_eq x.isLt hmul.symm⟩
    have hcast : finSum ((r1 + 1) * r2) f = finSum (r1 * r2 + r2) g := by
      generalize hEq : (r1 + 1) * r2 = m at f hmul
      subst hmul
      rfl
    rw [hcast, finSum_add_split]
    dsimp only [finSum]
    rw [ih (fun x => g ⟨x.val, Nat.lt_of_lt_of_le x.isLt (Nat.le_add_right (r1 * r2) r2)⟩)]
    rfl

private theorem prodFst_prodIdx {r1 r2 : Nat} (hr2 : 0 < r2) (i : Fin r1) (j : Fin r2) :
    prodFst hr2 (prodIdx i j) = i := by
  apply Fin.ext
  dsimp only [prodFst, prodIdx]
  rw [Nat.mul_comm, Nat.mul_add_div hr2, Nat.div_eq_of_lt j.isLt, Nat.add_zero]

private theorem prodSnd_prodIdx {r1 r2 : Nat} (hr2 : 0 < r2) (i : Fin r1) (j : Fin r2) :
    prodSnd hr2 (prodIdx i j) = j := by
  apply Fin.ext
  dsimp only [prodSnd, prodIdx]
  rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]

private theorem prodIdx_eta {r1 r2 : Nat} (hr2 : 0 < r2) (x : Fin (r1 * r2)) :
    prodIdx (prodFst hr2 x) (prodSnd hr2 x) = x := by
  apply Fin.ext
  dsimp only [prodIdx, prodFst, prodSnd]
  rw [Nat.mul_comm]
  exact Nat.div_add_mod x.val r2

private theorem prodIdx_eq_iff {r1 r2 : Nat} (hr2 : 0 < r2)
    (x y : Fin (r1 * r2)) :
    x = y ↔ prodFst hr2 x = prodFst hr2 y ∧ prodSnd hr2 x = prodSnd hr2 y := by
  constructor
  · intro h; subst h; exact ⟨rfl, rfl⟩
  · intro ⟨h1, h2⟩
    rw [← prodIdx_eta hr2 x, ← prodIdx_eta hr2 y, h1, h2]

private def deligneProd (R1 R2 : IntFusionRing) : IntFusionRing where
  rank := R1.rank * R2.rank
  rank_pos := Nat.mul_pos R1.rank_pos R2.rank_pos
  unitIdx := prodIdx R1.unitIdx R2.unitIdx
  dual := fun x => prodIdx (R1.dual (prodFst R2.rank_pos x)) (R2.dual (prodSnd R2.rank_pos x))
  dual_unit := by
    rw [prodFst_prodIdx, prodSnd_prodIdx, R1.dual_unit, R2.dual_unit]
  dual_invol := fun x => by
    rw [prodFst_prodIdx, prodSnd_prodIdx, R1.dual_invol, R2.dual_invol, prodIdx_eta]
  N := fun x y z =>
    R1.N (prodFst R2.rank_pos x) (prodFst R2.rank_pos y) (prodFst R2.rank_pos z) *
    R2.N (prodSnd R2.rank_pos x) (prodSnd R2.rank_pos y) (prodSnd R2.rank_pos z)
  left_unit := fun x y => by
    rw [prodFst_prodIdx, prodSnd_prodIdx, R1.left_unit, R2.left_unit]
    rcases Decidable.em (prodFst R2.rank_pos x = prodFst R2.rank_pos y) with h1 | h1
    · rcases Decidable.em (prodSnd R2.rank_pos x = prodSnd R2.rank_pos y) with h2 | h2
      · have hxy : x = y := (prodIdx_eq_iff R2.rank_pos x y).2 ⟨h1, h2⟩
        rw [if_pos h1, if_pos h2, if_pos hxy]
      · have hxy : x ≠ y := fun h => h2 ((prodIdx_eq_iff R2.rank_pos x y).1 h).2
        rw [if_pos h1, if_neg h2, if_neg hxy]
    · have hxy : x ≠ y := fun h => h1 ((prodIdx_eq_iff R2.rank_pos x y).1 h).1
      rw [if_neg h1, if_neg hxy, Nat.zero_mul]
  right_unit := fun x y => by
    rw [prodFst_prodIdx, prodSnd_prodIdx, R1.right_unit, R2.right_unit]
    rcases Decidable.em (prodFst R2.rank_pos x = prodFst R2.rank_pos y) with h1 | h1
    · rcases Decidable.em (prodSnd R2.rank_pos x = prodSnd R2.rank_pos y) with h2 | h2
      · have hxy : x = y := (prodIdx_eq_iff R2.rank_pos x y).2 ⟨h1, h2⟩
        rw [if_pos h1, if_pos h2, if_pos hxy]
      · have hxy : x ≠ y := fun h => h2 ((prodIdx_eq_iff R2.rank_pos x y).1 h).2
        rw [if_pos h1, if_neg h2, if_neg hxy]
    · have hxy : x ≠ y := fun h => h1 ((prodIdx_eq_iff R2.rank_pos x y).1 h).1
      rw [if_neg h1, if_neg hxy, Nat.zero_mul]
  rigid_unit := fun x y => by
    rw [prodFst_prodIdx, prodSnd_prodIdx, R1.rigid_unit, R2.rigid_unit]
    rcases Decidable.em (prodFst R2.rank_pos y = R1.dual (prodFst R2.rank_pos x)) with h1 | h1
    · rcases Decidable.em (prodSnd R2.rank_pos y = R2.dual (prodSnd R2.rank_pos x)) with h2 | h2
      · have hy : y = prodIdx (R1.dual (prodFst R2.rank_pos x)) (R2.dual (prodSnd R2.rank_pos x)) := by
          rw [← h1, ← h2, prodIdx_eta]
        rw [if_pos h1, if_pos h2, if_pos hy]
      · have hy : y ≠ prodIdx (R1.dual (prodFst R2.rank_pos x)) (R2.dual (prodSnd R2.rank_pos x)) := by
          intro h
          have hs := congrArg (prodSnd R2.rank_pos) h
          rw [prodSnd_prodIdx] at hs
          exact h2 hs
        rw [if_pos h1, if_neg h2, if_neg hy]
    · have hy : y ≠ prodIdx (R1.dual (prodFst R2.rank_pos x)) (R2.dual (prodSnd R2.rank_pos x)) := by
        intro h
        have hf := congrArg (prodFst R2.rank_pos) h
        rw [prodFst_prodIdx] at hf
        exact h1 hf
      rw [if_neg h1, if_neg hy, Nat.zero_mul]
  frob_left := fun x y z => by
    rw [prodFst_prodIdx, prodSnd_prodIdx, ← R1.frob_left, ← R2.frob_left]
  frob_right := fun x y z => by
    rw [prodFst_prodIdx, prodSnd_prodIdx, ← R1.frob_right, ← R2.frob_right]
  assoc := fun x y z w => by
    rw [finSum_prod, finSum_prod]
    have hL : finSum R1.rank (fun m1 => finSum R2.rank (fun m2 =>
        (R1.N (prodFst R2.rank_pos x) (prodFst R2.rank_pos y) (prodFst R2.rank_pos (prodIdx m1 m2)) *
         R2.N (prodSnd R2.rank_pos x) (prodSnd R2.rank_pos y) (prodSnd R2.rank_pos (prodIdx m1 m2))) *
        (R1.N (prodFst R2.rank_pos (prodIdx m1 m2)) (prodFst R2.rank_pos z) (prodFst R2.rank_pos w) *
         R2.N (prodSnd R2.rank_pos (prodIdx m1 m2)) (prodSnd R2.rank_pos z) (prodSnd R2.rank_pos w)))) =
      finSum R1.rank (fun m1 =>
        R1.N (prodFst R2.rank_pos x) (prodFst R2.rank_pos y) m1 *
        R1.N m1 (prodFst R2.rank_pos z) (prodFst R2.rank_pos w)) *
      finSum R2.rank (fun m2 =>
        R2.N (prodSnd R2.rank_pos x) (prodSnd R2.rank_pos y) m2 *
        R2.N m2 (prodSnd R2.rank_pos z) (prodSnd R2.rank_pos w)) := by
      rw [← finSum_mul_right]
      apply finSum_congr
      intro m1
      rw [← finSum_mul_left]
      apply finSum_congr
      intro m2
      rw [prodFst_prodIdx, prodSnd_prodIdx]
      have hre : ∀ a b c d : Nat, (a * b) * (c * d) = (a * c) * (b * d) := fun a b c d => by
        rw [Nat.mul_assoc, ← Nat.mul_assoc b c d, Nat.mul_comm b c, Nat.mul_assoc c b d,
            ← Nat.mul_assoc]
      exact hre _ _ _ _
    have hR : finSum R1.rank (fun m1 => finSum R2.rank (fun m2 =>
        (R1.N (prodFst R2.rank_pos x) (prodFst R2.rank_pos (prodIdx m1 m2)) (prodFst R2.rank_pos w) *
         R2.N (prodSnd R2.rank_pos x) (prodSnd R2.rank_pos (prodIdx m1 m2)) (prodSnd R2.rank_pos w)) *
        (R1.N (prodFst R2.rank_pos y) (prodFst R2.rank_pos z) (prodFst R2.rank_pos (prodIdx m1 m2)) *
         R2.N (prodSnd R2.rank_pos y) (prodSnd R2.rank_pos z) (prodSnd R2.rank_pos (prodIdx m1 m2))))) =
      finSum R1.rank (fun m1 =>
        R1.N (prodFst R2.rank_pos x) m1 (prodFst R2.rank_pos w) *
        R1.N (prodFst R2.rank_pos y) (prodFst R2.rank_pos z) m1) *
      finSum R2.rank (fun m2 =>
        R2.N (prodSnd R2.rank_pos x) m2 (prodSnd R2.rank_pos w) *
        R2.N (prodSnd R2.rank_pos y) (prodSnd R2.rank_pos z) m2) := by
      rw [← finSum_mul_right]
      apply finSum_congr
      intro m1
      rw [← finSum_mul_left]
      apply finSum_congr
      intro m2
      rw [prodFst_prodIdx, prodSnd_prodIdx]
      have hre : ∀ a b c d : Nat, (a * b) * (c * d) = (a * c) * (b * d) := fun a b c d => by
        rw [Nat.mul_assoc, ← Nat.mul_assoc b c d, Nat.mul_comm b c, Nat.mul_assoc c b d,
            ← Nat.mul_assoc]
      exact hre _ _ _ _
    rw [hL, hR, R1.assoc, R2.assoc]
  fpdim := fun x => R1.fpdim (prodFst R2.rank_pos x) * R2.fpdim (prodSnd R2.rank_pos x)
  fpdim_pos := fun x => Nat.mul_pos (R1.fpdim_pos _) (R2.fpdim_pos _)
  fpdim_unit := by
    rw [prodFst_prodIdx, prodSnd_prodIdx, R1.fpdim_unit, R2.fpdim_unit]
  fpdim_dual := fun x => by
    rw [prodFst_prodIdx, prodSnd_prodIdx, R1.fpdim_dual, R2.fpdim_dual]
  fpdim_mul := fun x y => by
    rw [finSum_prod]
    have hR : finSum R1.rank (fun k1 => finSum R2.rank (fun k2 =>
        (R1.N (prodFst R2.rank_pos x) (prodFst R2.rank_pos y) (prodFst R2.rank_pos (prodIdx k1 k2)) *
         R2.N (prodSnd R2.rank_pos x) (prodSnd R2.rank_pos y) (prodSnd R2.rank_pos (prodIdx k1 k2))) *
        (R1.fpdim (prodFst R2.rank_pos (prodIdx k1 k2)) *
         R2.fpdim (prodSnd R2.rank_pos (prodIdx k1 k2))))) =
      finSum R1.rank (fun k1 =>
        R1.N (prodFst R2.rank_pos x) (prodFst R2.rank_pos y) k1 * R1.fpdim k1) *
      finSum R2.rank (fun k2 =>
        R2.N (prodSnd R2.rank_pos x) (prodSnd R2.rank_pos y) k2 * R2.fpdim k2) := by
      rw [← finSum_mul_right]
      apply finSum_congr
      intro k1
      rw [← finSum_mul_left]
      apply finSum_congr
      intro k2
      rw [prodFst_prodIdx, prodSnd_prodIdx]
      have hre : ∀ a b c d : Nat, (a * b) * (c * d) = (a * c) * (b * d) := fun a b c d => by
        rw [Nat.mul_assoc, ← Nat.mul_assoc b c d, Nat.mul_comm b c, Nat.mul_assoc c b d,
            ← Nat.mul_assoc]
      exact hre _ _ _ _
    rw [hR, ← R1.fpdim_mul, ← R2.fpdim_mul]
    rw [Nat.mul_assoc, ← Nat.mul_assoc (R2.fpdim _) (R1.fpdim _), Nat.mul_comm (R2.fpdim _) (R1.fpdim _),
        Nat.mul_assoc (R1.fpdim _) (R2.fpdim _), ← Nat.mul_assoc]

private theorem totalFPdim_deligneProd (R1 R2 : IntFusionRing) :
    totalFPdim (deligneProd R1 R2) = totalFPdim R1 * totalFPdim R2 := by
  dsimp only [totalFPdim, deligneProd]
  rw [finSum_prod, ← finSum_mul_right]
  apply finSum_congr
  intro i
  rw [← finSum_mul_left]
  apply finSum_congr
  intro j
  rw [prodFst_prodIdx, prodSnd_prodIdx]
  rw [Nat.mul_assoc, ← Nat.mul_assoc (R2.fpdim j) (R1.fpdim i),
      Nat.mul_comm (R2.fpdim j) (R1.fpdim i), Nat.mul_assoc (R1.fpdim i) (R2.fpdim j),
      ← Nat.mul_assoc]

private theorem deligneProd_properties (R1 R2 : IntFusionRing) :
    ∃ P : IntFusionRing,
      ∃ hRank : P.rank = R1.rank * R2.rank,
        (∀ (i : Fin R1.rank) (j : Fin R2.rank),
          P.fpdim (Fin.cast hRank.symm (prodIdx i j)) = R1.fpdim i * R2.fpdim j) ∧
        totalFPdim P = totalFPdim R1 * totalFPdim R2 ∧
        (IsFrobeniusType R1 -> IsFrobeniusType R2 -> IsFrobeniusType P) ∧
        (IsWeaklyFrobenius R1 -> IsWeaklyFrobenius R2 -> IsWeaklyFrobenius P) := by
  refine ⟨deligneProd R1 R2, rfl, ?_, totalFPdim_deligneProd R1 R2, ?_, ?_⟩
  · intro i j
    dsimp only [deligneProd, Fin.cast]
    rw [prodFst_prodIdx, prodSnd_prodIdx]
  · intro hF1 hF2 x
    rw [totalFPdim_deligneProd]
    exact Nat.mul_dvd_mul (hF1 (prodFst R2.rank_pos x)) (hF2 (prodSnd R2.rank_pos x))
  · intro hW1 hW2
    rw [(wf_characterizations (deligneProd R1 R2)).1]
    intro x p hp hpd
    rw [totalFPdim_deligneProd]
    rcases prime_dvd_mul hp hpd with h1 | h2
    · exact Nat.dvd_mul_right_of_dvd ((wf_characterizations R1).1.1 hW1 (prodFst R2.rank_pos x) p hp h1) _
    · exact Nat.dvd_mul_left_of_dvd ((wf_characterizations R2).1.1 hW2 (prodSnd R2.rank_pos x) p hp h2) _

/-! ## Part 3: Concrete Non-Degenerate Witnesses Separating All Three Tiers -/

private def z2Ring : IntFusionRing where
  rank := 2
  rank_pos := by decide
  unitIdx := ⟨0, by decide⟩
  dual := fun i => i
  dual_unit := by decide
  dual_invol := by decide
  N := fun i j k => if (i.val + j.val) % 2 = k.val then 1 else 0
  left_unit := by decide
  right_unit := by decide
  rigid_unit := by decide
  frob_left := by decide
  frob_right := by decide
  assoc := by decide
  fpdim := fun _ => 1
  fpdim_pos := by decide
  fpdim_unit := by decide
  fpdim_dual := by decide
  fpdim_mul := by decide

private def repS3N (i j k : Fin 3) : Nat :=
  if i.val = 0 then (if j = k then 1 else 0)
  else if j.val = 0 then (if i = k then 1 else 0)
  else if k.val = 0 then (if i = j then 1 else 0)
  else if i.val = 1 && j.val = 1 then 0
  else if i.val = 1 || j.val = 1 then (if (i.val = 2 || j.val = 2) && k.val = 2 then 1 else 0)
  else 1

private def repS3Ring : IntFusionRing where
  rank := 3
  rank_pos := by decide
  unitIdx := ⟨0, by decide⟩
  dual := fun i => i
  dual_unit := by decide
  dual_invol := by decide
  N := repS3N
  left_unit := by decide
  right_unit := by decide
  rigid_unit := by decide
  frob_left := by decide
  frob_right := by decide
  assoc := by decide
  fpdim := fun i => if i.val = 2 then 2 else 1
  fpdim_pos := by decide
  fpdim_unit := by decide
  fpdim_dual := by decide
  fpdim_mul := by decide

private def notWfN (i j k : Fin 4) : Nat :=
  let a := min (min i.val j.val) k.val
  let c := max (max i.val j.val) k.val
  let b := i.val + j.val + k.val - a - c
  if a = 0 then (if b = c then 1 else 0)
  else if a = 1 then (if b = c && 2 ≤ b then 1 else 0)
  else if a = 2 && b = 2 && c = 2 then 1
  else if a = 2 && b = 2 && c = 3 then 0
  else if a = 2 && b = 3 && c = 3 then 2
  else if a = 3 && b = 3 && c = 3 then 1
  else 0

private def notWfRing : IntFusionRing where
  rank := 4
  rank_pos := by decide
  unitIdx := ⟨0, by decide⟩
  dual := fun i => i
  dual_unit := by decide
  dual_invol := by decide
  N := notWfN
  left_unit := by decide
  right_unit := by decide
  rigid_unit := by decide
  frob_left := by decide
  frob_right := by decide
  assoc := by decide
  fpdim := fun i =>
    match i.val with
    | 0 => 1
    | 1 => 1
    | 2 => 2
    | _ => 3
  fpdim_pos := by decide
  fpdim_unit := by decide
  fpdim_dual := by decide
  fpdim_mul := by decide

private def wfNotFrobDual (i : Fin 5) : Fin 5 :=
  match i.val with
  | 0 => ⟨0, by decide⟩
  | 1 => ⟨2, by decide⟩
  | 2 => ⟨1, by decide⟩
  | 3 => ⟨3, by decide⟩
  | _ => ⟨4, by decide⟩

private def wfNotFrobN (i j k : Fin 5) : Nat :=
  if i.val < 3 && j.val < 3 then
    if (i.val + j.val) % 3 = k.val then 1 else 0
  else if i.val < 3 && 3 ≤ j.val then
    if j.val = k.val then 1 else 0
  else if 3 ≤ i.val && j.val < 3 then
    if i.val = k.val then 1 else 0
  else if k.val < 3 then
    if i.val = j.val then 1 else 0
  else
    let a := min (min i.val j.val) k.val
    let c := max (max i.val j.val) k.val
    let b := i.val + j.val + k.val - a - c
    if a = 3 && b = 3 && c = 3 then 1
    else if a = 3 && b = 3 && c = 4 then 3
    else if a = 3 && b = 4 && c = 4 then 4
    else if a = 4 && b = 4 && c = 4 then 6
    else 0

private def wfNotFrobRing : IntFusionRing where
  rank := 5
  rank_pos := by decide
  unitIdx := ⟨0, by decide⟩
  dual := wfNotFrobDual
  dual_unit := by decide
  dual_invol := by decide
  N := wfNotFrobN
  left_unit := by decide
  right_unit := by decide
  rigid_unit := by decide
  frob_left := by decide
  frob_right := by decide
  assoc := by decide
  fpdim := fun i =>
    match i.val with
    | 0 => 1
    | 1 => 1
    | 2 => 1
    | 3 => 6
    | _ => 9
  fpdim_pos := by decide
  fpdim_unit := by decide
  fpdim_dual := by decide
  fpdim_mul := by decide

private theorem prime_two : IsPrimeNat 2 := by
  refine ⟨Nat.le_refl 2, fun d hd => ?_⟩
  have hle : d ≤ 2 := Nat.le_of_dvd (by decide) hd
  have hpos : 0 < d := by
    cases d with
    | zero => rcases hd with ⟨q, hq⟩; rw [Nat.zero_mul] at hq; omega
    | succ _ => exact Nat.succ_pos _
  omega

theorem main_proof : type_of% @OMA.S_mo_430689.main := by
  refine ⟨wf_characterizations, deligneProd_properties, ?_⟩
  refine ⟨repS3Ring, wfNotFrobRing, notWfRing, z2Ring, deligneProd notWfRing z2Ring,
    ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨rfl, rfl, ?_, ?_⟩
    · intro hp
      have h := hp ⟨2, by decide⟩
      change (2 : Nat) = 1 at h
      omega
    · intro i
      have htot : totalFPdim repS3Ring = 6 := rfl
      rw [htot]
      rcases i with ⟨v, hv⟩
      have hv' : v < 3 := hv
      match v, hv' with
      | 0, _ => exact ⟨6, rfl⟩
      | 1, _ => exact ⟨6, rfl⟩
      | 2, _ => exact ⟨3, rfl⟩
      | _ + 3, hv' => exact False.elim (by omega)
  · refine ⟨rfl, rfl, ?_, ?_⟩
    · intro i
      have htot : totalFPdim wfNotFrobRing = 120 := rfl
      rcases i with ⟨v, hv⟩
      have hv' : v < 5 := hv
      match v, hv' with
      | 0, _ => exact ⟨1, by decide, by rw [htot]; change 1 ∣ 120 ^ 1; exact ⟨120, by decide⟩⟩
      | 1, _ => exact ⟨1, by decide, by rw [htot]; change 1 ∣ 120 ^ 1; exact ⟨120, by decide⟩⟩
      | 2, _ => exact ⟨1, by decide, by rw [htot]; change 1 ∣ 120 ^ 1; exact ⟨120, by decide⟩⟩
      | 3, _ => exact ⟨1, by decide, by rw [htot]; change 6 ∣ 120 ^ 1; exact ⟨20, by decide⟩⟩
      | 4, _ => exact ⟨2, by decide, by rw [htot]; change 9 ∣ 120 ^ 2; exact ⟨1600, by decide⟩⟩
      | _ + 5, hv' => exact False.elim (by omega)
    · intro hf
      have h := hf ⟨4, by decide⟩
      change 9 ∣ 120 at h
      rcases h with ⟨k, hk⟩
      omega
  · refine ⟨rfl, rfl, ?_⟩
    intro hwf
    have h2 : 2 ∣ notWfRing.fpdim ⟨2, by decide⟩ := by
      change 2 ∣ 2
      exact Nat.dvd_refl 2
    have hpr := (wf_characterizations notWfRing).1.1 hwf ⟨2, by decide⟩ 2 prime_two h2
    change 2 ∣ 15 at hpr
    rcases hpr with ⟨k, hk⟩
    omega
  · exact ⟨rfl, fun _ => rfl, rfl⟩
  · refine ⟨rfl, totalFPdim_deligneProd notWfRing z2Ring, ?_⟩
    intro x
    rw [totalFPdim_deligneProd]
    change notWfRing.fpdim (prodFst z2Ring.rank_pos x) * 1 ∣ 15 * 2
    rw [Nat.mul_one]
    rcases prodFst z2Ring.rank_pos x with ⟨v, hv⟩
    have hv' : v < 4 := hv
    match v, hv' with
    | 0, _ => exact ⟨30, rfl⟩
    | 1, _ => exact ⟨30, rfl⟩
    | 2, _ => exact ⟨15, rfl⟩
    | 3, _ => exact ⟨10, rfl⟩
    | _ + 4, hv' => exact False.elim (by omega)

end OMA.P_mo_430689

theorem OMA.solution : type_of% @OMA.S_mo_430689.main :=
  OMA.P_mo_430689.main_proof
