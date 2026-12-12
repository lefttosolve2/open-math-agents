import OMAStatements.S_mo_390413

open OMA.S_mo_390413

namespace Mo390413Proof

def reflectFin (n : ℕ) (x : Fin n) : Fin n :=
  ⟨n - 1 - x.1, by
    have hx := x.isLt
    omega⟩

theorem reflectFin_involutive (n : ℕ) : Function.Involutive (reflectFin n) := by
  intro x
  apply Fin.ext
  simp [reflectFin]
  have hx := x.isLt
  omega

theorem reflectFin_ne_self (m : ℕ) (x : Fin (2 * m)) : reflectFin (2 * m) x ≠ x := by
  intro h
  have hv := congrArg Fin.val h
  simp [reflectFin] at hv
  have hx := x.isLt
  omega

theorem pairDiff_reflectFin (n : ℕ) (p : Sym2 (Fin n)) :
    pairDiff n (Sym2.map (reflectFin n) p) = pairDiff n p := by
  induction p with
  | _ x y =>
    simp [pairDiff, reflectFin]
    have hx := x.isLt
    have hy := y.isLt
    omega


def reflectPair (n : ℕ) : Sym2 (Fin n) → Sym2 (Fin n) :=
  Sym2.map (reflectFin n)

theorem reflectPair_involutive (n : ℕ) : Function.Involutive (reflectPair n) := by
  intro p
  unfold reflectPair
  rw [Sym2.map_map]
  have hcomp : reflectFin n ∘ reflectFin n = id := funext (reflectFin_involutive n)
  rw [hcomp]
  exact congrFun Sym2.map_id p

theorem reflectPair_injective (n : ℕ) : Function.Injective (reflectPair n) :=
  (reflectPair_involutive n).injective

theorem pairDiff_reflectPair (n : ℕ) (p : Sym2 (Fin n)) :
    pairDiff n (reflectPair n p) = pairDiff n p := by
  unfold reflectPair
  exact pairDiff_reflectFin n p

def reflectFinset (n : ℕ) (M : Finset (Sym2 (Fin n))) : Finset (Sym2 (Fin n)) :=
  M.image (reflectPair n)

theorem reflectFinset_involutive (n : ℕ) : Function.Involutive (reflectFinset n) := by
  intro M
  unfold reflectFinset
  rw [Finset.image_image]
  have hcomp : reflectPair n ∘ reflectPair n = id := funext (reflectPair_involutive n)
  rw [hcomp, Finset.image_id]

def mirrorCore (n : ℕ) (x : Fin n) : Sym2 (Fin n) :=
  s(x, reflectFin n x)

def mirrorPairs (n : ℕ) : Finset (Sym2 (Fin n)) :=
  Finset.univ.image (mirrorCore n)

theorem reflectPair_mirrorCore (n : ℕ) (x : Fin n) :
    reflectPair n (mirrorCore n x) = mirrorCore n x := by
  unfold mirrorCore reflectPair
  rw [Sym2.map_mk, reflectFin_involutive]
  exact Sym2.eq_swap

theorem mem_mirrorPairs {n : ℕ} {p : Sym2 (Fin n)} :
    p ∈ mirrorPairs n ↔ ∃ x : Fin n, p = mirrorCore n x := by
  unfold mirrorPairs
  rw [Finset.mem_image]
  constructor
  · rintro ⟨x, _, hx⟩
    exact ⟨x, hx.symm⟩
  · rintro ⟨x, hx⟩
    exact ⟨x, Finset.mem_univ x, hx.symm⟩

theorem eq_mirrorCore_of_mem_of_fixed (m : ℕ) {p : Sym2 (Fin (2 * m))} {x : Fin (2 * m)}
    (hpfix : reflectPair (2 * m) p = p) (hx : x ∈ p) :
    p = mirrorCore (2 * m) x := by
  induction p with
  | _ a b =>
    have hpfix' : s(reflectFin (2 * m) a, reflectFin (2 * m) b) = s(a, b) := hpfix
    rw [Sym2.eq_iff] at hpfix'
    rcases hpfix' with ⟨hfixa, _⟩ | ⟨hfixab, _⟩
    · exact False.elim (reflectFin_ne_self m a hfixa)
    · subst b
      rw [Sym2.mem_iff] at hx
      rcases hx with rfl | hx
      · rfl
      · subst x
        calc
          s(a, reflectFin (2 * m) a) = s(reflectFin (2 * m) a, a) := Sym2.eq_swap
          _ = mirrorCore (2 * m) (reflectFin (2 * m) a) := by
            rw [mirrorCore, reflectFin_involutive]

theorem mirrorCore_eq_of_pairDiff_eq (m : ℕ) {x y : Fin (2 * m)}
    (h : pairDiff (2 * m) (mirrorCore (2 * m) x) =
      pairDiff (2 * m) (mirrorCore (2 * m) y)) :
    mirrorCore (2 * m) x = mirrorCore (2 * m) y := by
  simp [mirrorCore, pairDiff, reflectFin] at h
  have hx := x.isLt
  have hy := y.isLt
  rw [Int.natAbs_eq_natAbs_iff] at h
  rcases h with hlin | hlin
  · have hxyv : x.1 = y.1 := by omega
    have hxy : x = y := Fin.ext hxyv
    subst y
    rfl
  · have hyv : y.1 = 2 * m - 1 - x.1 := by omega
    have hyrefl : y = reflectFin (2 * m) x := by
      apply Fin.ext
      simp [reflectFin]
      omega
    subst y
    calc
      mirrorCore (2 * m) x = s(x, reflectFin (2 * m) x) := rfl
      _ = s(reflectFin (2 * m) x, x) := Sym2.eq_swap
      _ = mirrorCore (2 * m) (reflectFin (2 * m) x) := by
        rw [mirrorCore, reflectFin_involutive]


theorem isDistinctDiffPairing_reflectFinset {n : ℕ} {M : Finset (Sym2 (Fin n))}
    (h : IsDistinctDiffPairing n M) : IsDistinctDiffPairing n (reflectFinset n M) := by
  rcases h with ⟨hdiag, hcover, hdiff⟩
  constructor
  · intro q hq
    simp [reflectFinset] at hq
    rcases hq with ⟨p, hp, rfl⟩
    have hinj : Function.Injective (reflectFin n) := (reflectFin_involutive n).injective
    rw [reflectPair, Sym2.isDiag_map hinj]
    exact hdiag p hp
  constructor
  · intro x
    let y := reflectFin n x
    rcases hcover y with ⟨p, hp, hpuniq⟩
    refine ⟨reflectPair n p, ⟨?_, ?_⟩, ?_⟩
    · simp [reflectFinset]
      exact ⟨p, hp.1, rfl⟩
    · rw [reflectPair, Sym2.mem_map]
      refine ⟨y, hp.2, ?_⟩
      dsimp [y]
      exact reflectFin_involutive n x
    · intro q hq
      rcases hq with ⟨hqM, hqx⟩
      simp [reflectFinset] at hqM
      rcases hqM with ⟨p0, hp0M, hqeq⟩
      rw [← hqeq] at hqx
      rw [reflectPair, Sym2.mem_map] at hqx
      rcases hqx with ⟨z, hzp0, hzx⟩
      have hzy : z = y := by
        calc
          z = reflectFin n (reflectFin n z) := (reflectFin_involutive n z).symm
          _ = reflectFin n x := by rw [hzx]
          _ = y := rfl
      have hyp0 : y ∈ p0 := by
        rwa [hzy] at hzp0
      have hp0eq : p0 = p := hpuniq p0 ⟨hp0M, hyp0⟩
      calc
        q = reflectPair n p0 := hqeq.symm
        _ = reflectPair n p := by rw [hp0eq]
  · intro q hq q' hq' hne
    simp [reflectFinset] at hq hq'
    rcases hq with ⟨p, hp, rfl⟩
    rcases hq' with ⟨p', hp', rfl⟩
    rw [pairDiff_reflectPair, pairDiff_reflectPair]
    have hpp : p ≠ p' := by
      intro hpp
      apply hne
      rw [hpp]
    exact hdiff p hp p' hp' hpp

theorem isDistinctDiffPairing_mirrorPairs (m : ℕ) :
    IsDistinctDiffPairing (2 * m) (mirrorPairs (2 * m)) := by
  constructor
  · intro p hp
    rw [mem_mirrorPairs] at hp
    rcases hp with ⟨x, rfl⟩
    intro hd
    rw [mirrorCore, Sym2.mk_isDiag_iff] at hd
    exact reflectFin_ne_self m x hd.symm
  constructor
  · intro x
    refine ⟨mirrorCore (2 * m) x, ⟨?_, ?_⟩, ?_⟩
    · rw [mem_mirrorPairs]
      exact ⟨x, rfl⟩
    · exact Sym2.mem_mk_left x (reflectFin (2 * m) x)
    · intro q hq
      rcases hq with ⟨hqM, hqx⟩
      rw [mem_mirrorPairs] at hqM
      rcases hqM with ⟨y, rfl⟩
      exact eq_mirrorCore_of_mem_of_fixed m (reflectPair_mirrorCore (2 * m) y) hqx
  · intro p hp q hq hne
    rw [mem_mirrorPairs] at hp hq
    rcases hp with ⟨x, rfl⟩
    rcases hq with ⟨y, rfl⟩
    intro hdiffeq
    exact hne (mirrorCore_eq_of_pairDiff_eq m hdiffeq)

theorem reflectFinset_mirrorPairs (n : ℕ) :
    reflectFinset n (mirrorPairs n) = mirrorPairs n := by
  ext p
  constructor
  · intro hp
    simp [reflectFinset] at hp
    rcases hp with ⟨q, hq, rfl⟩
    rw [mem_mirrorPairs] at hq
    rcases hq with ⟨x, rfl⟩
    rw [reflectPair_mirrorCore]
    rw [mem_mirrorPairs]
    exact ⟨x, rfl⟩
  · intro hp
    rw [mem_mirrorPairs] at hp
    rcases hp with ⟨x, rfl⟩
    simp [reflectFinset]
    refine ⟨mirrorCore n x, ?_, reflectPair_mirrorCore n x⟩
    rw [mem_mirrorPairs]
    exact ⟨x, rfl⟩

theorem reflectPair_eq_of_mem_fixed (m : ℕ) {M : Finset (Sym2 (Fin (2 * m)))}
    (hvalid : IsDistinctDiffPairing (2 * m) M)
    (hfix : reflectFinset (2 * m) M = M) {p : Sym2 (Fin (2 * m))} (hp : p ∈ M) :
    reflectPair (2 * m) p = p := by
  rcases hvalid with ⟨_, _, hdiff⟩
  have hq : reflectPair (2 * m) p ∈ M := by
    have hq0 : reflectPair (2 * m) p ∈ reflectFinset (2 * m) M := by
      simp [reflectFinset]
      exact ⟨p, hp, rfl⟩
    rwa [hfix] at hq0
  by_contra hne
  exact (hdiff (reflectPair (2 * m) p) hq p hp hne) (pairDiff_reflectPair (2 * m) p)

theorem eq_mirrorPairs_of_fixed (m : ℕ) {M : Finset (Sym2 (Fin (2 * m)))}
    (hvalid : IsDistinctDiffPairing (2 * m) M)
    (hfix : reflectFinset (2 * m) M = M) :
    M = mirrorPairs (2 * m) := by
  rcases hvalid with ⟨hnd, hcover, hdiff⟩
  ext p
  constructor
  · intro hp
    have hfixed : reflectPair (2 * m) p = p :=
      reflectPair_eq_of_mem_fixed m ⟨hnd, hcover, hdiff⟩ hfix hp
    have hcore := eq_mirrorCore_of_mem_of_fixed m hfixed (Sym2.out_fst_mem p)
    rw [mem_mirrorPairs]
    exact ⟨p.out.1, hcore⟩
  · intro hp
    rw [mem_mirrorPairs] at hp
    rcases hp with ⟨x, rfl⟩
    rcases hcover x with ⟨q, hq, -⟩
    have hqM : q ∈ M := hq.1
    have hxq : x ∈ q := hq.2
    have hqfix : reflectPair (2 * m) q = q :=
      reflectPair_eq_of_mem_fixed m ⟨hnd, hcover, hdiff⟩ hfix hqM
    have hqeq : q = mirrorCore (2 * m) x :=
      eq_mirrorCore_of_mem_of_fixed m hqfix hxq
    rw [← hqeq]
    exact hqM


abbrev GoodPairing (m : ℕ) :=
  {M : Finset (Sym2 (Fin (2 * m))) // IsDistinctDiffPairing (2 * m) M}

noncomputable instance goodPairingFintype (m : ℕ) : Fintype (GoodPairing m) :=
  Fintype.ofFinite _

def reflectGood (m : ℕ) (x : GoodPairing m) : GoodPairing m :=
  ⟨reflectFinset (2 * m) x.1, isDistinctDiffPairing_reflectFinset x.2⟩

theorem reflectGood_involutive (m : ℕ) : Function.Involutive (reflectGood m) := by
  intro x
  apply Subtype.ext
  exact reflectFinset_involutive (2 * m) x.1


def reflectGoodEnd (m : ℕ) : Function.End (GoodPairing m) := reflectGood m

instance reflectGoodEndFixedPointsDecidable (m : ℕ) :
    DecidablePred (· ∈ (reflectGoodEnd m).fixedPoints) :=
  fun x => Function.fixedPoints.decidable (reflectGoodEnd m) x

def centralGood (m : ℕ) : GoodPairing m :=
  ⟨mirrorPairs (2 * m), isDistinctDiffPairing_mirrorPairs m⟩

theorem reflectGood_central (m : ℕ) :
    reflectGood m (centralGood m) = centralGood m := by
  apply Subtype.ext
  exact reflectFinset_mirrorPairs (2 * m)

theorem good_eq_central_of_fixed {m : ℕ} {x : GoodPairing m}
    (hf : reflectGood m x = x) : x = centralGood m := by
  apply Subtype.ext
  have hval := congrArg Subtype.val hf
  exact eq_mirrorPairs_of_fixed m x.2 hval

theorem fixedPoints_reflectGood_card (m : ℕ) :
    Fintype.card (reflectGoodEnd m).fixedPoints = 1 := by
  rw [Fintype.card_eq_one_iff]
  refine ⟨⟨centralGood m, reflectGood_central m⟩, ?_⟩
  rintro ⟨x, hx⟩
  apply Subtype.ext
  exact good_eq_central_of_fixed hx

theorem reflectGood_pow_two_eq_one (m : ℕ) :
    reflectGoodEnd m ^ (2 ^ 1) = 1 := by
  funext x
  change (reflectGood m ∘ reflectGood m) x = x
  exact reflectGood_involutive m x

theorem T_eq_card_good (m : ℕ) : T m = Fintype.card (GoodPairing m) := by
  classical
  unfold T GoodPairing
  exact (Fintype.card_subtype _).symm

theorem odd_T (m : ℕ) : Odd (T m) := by
  rw [T_eq_card_good]
  have hmod := Equiv.Perm.card_fixedPoints_modEq
    (α := GoodPairing m) (f := reflectGoodEnd m) (p := 2) (n := 1)
    (reflectGood_pow_two_eq_one m)
  rw [fixedPoints_reflectGood_card m] at hmod
  rw [Nat.ModEq] at hmod
  exact Nat.odd_iff.mpr (by simpa using hmod)

end Mo390413Proof

theorem OMA.solution : type_of% @OMA.S_mo_390413.main := by
  intro m
  exact Mo390413Proof.odd_T m
