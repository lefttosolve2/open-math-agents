import OMAStatements.S_mo_499500

namespace OMA.X_mo_499500

open OMA.S_mo_499500 Polynomial MonoidAlgebra
open scoped Pointwise Polynomial

abbrev Words := FreeMonoid Bool
abbrev WordRing (K : Type) [Semiring K] := MonoidAlgebra K Words

noncomputable def scalar (K : Type) [Semiring K] : K →+* WordRing K := singleOneRingHom

lemma scalar_injective (K : Type) [Semiring K] : Function.Injective (scalar K) := by
  intro a b h
  simpa [scalar, singleOneRingHom] using
    congrArg (fun z : WordRing K => z.coeff 1) h

lemma length_power (a : Words) (n : ℕ) : (a ^ n).length = n * a.length := by
  induction n with
  | zero => simp
  | succ n ih => simp [pow_succ, ih, Nat.succ_mul]

lemma length_bound_power {K : Type} [Semiring K] {x : WordRing K} {D : ℕ}
    (hx : ∀ a ∈ x.coeff.support, FreeMonoid.length a ≤ D) (n : ℕ) :
    ∀ a ∈ (x ^ n).coeff.support, FreeMonoid.length a ≤ n * D := by
  classical
  induction n with
  | zero =>
    intro a ha
    by_cases h : a = 1
    · simp [h]
    · have hne := Finsupp.mem_support_iff.mp ha
      exfalso
      apply hne
      simp [MonoidAlgebra.one_def, coeff_single, Ne.symm h]
  | succ n ih =>
    rw [pow_succ]
    intro a ha
    obtain ⟨b, hb, c, hc, rfl⟩ := Finset.mem_mul.mp
      (support_coeff_mul_subset _ _ ha)
    simpa [Nat.succ_mul] using Nat.add_le_add (ih b hb) (hx c hc)

lemma split_word {a b c d : Words} (hab : a * b = c * d)
    (hlen : a.length = c.length) : a = c ∧ b = d := by
  have h := congrArg FreeMonoid.toList hab
  rw [FreeMonoid.toList_mul, FreeMonoid.toList_mul] at h
  have ha := congrArg (List.take a.length) h
  change a.toList.length = c.toList.length at hlen
  change List.take a.toList.length (a.toList ++ b.toList) =
    List.take a.toList.length (c.toList ++ d.toList) at ha
  rw [List.take_left, hlen, List.take_left] at ha
  have hac : a = c := congrArg FreeMonoid.ofList ha
  exact ⟨hac, mul_left_cancel (by simpa only [hac] using hab)⟩

lemma leading_word_power {K : Type} [Semiring K] {x : WordRing K} {w : Words}
    (hw : ∀ a ∈ x.coeff.support, FreeMonoid.length a ≤ w.length) (n : ℕ) :
    (x ^ n).coeff (w ^ n) = (x.coeff w) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ x, pow_succ w, pow_succ (x.coeff w), ← ih]
    apply coeff_mul_mul_of_uniqueMul
    intro a b ha hb h
    have ha' := length_bound_power hw n a ha
    have hb' := hw b hb
    have hsum := congrArg FreeMonoid.length h
    simp only [FreeMonoid.length_mul, length_power] at hsum
    exact split_word h (by rw [length_power]; omega)

lemma exists_long_word {K : Type} [Semiring K] (x : WordRing K)
    (hx : ∀ a : K, scalar K a ≠ x) :
    ∃ w ∈ x.coeff.support, 0 < w.length ∧
      ∀ v ∈ x.coeff.support, FreeMonoid.length v ≤ w.length := by
  classical
  have hn : x ≠ 0 := fun h => hx 0 (by simp [h])
  have hnonempty : x.coeff.support.Nonempty := by
    apply Finsupp.support_nonempty_iff.mpr
    simpa using hn
  obtain ⟨w, hw, hmax⟩ := Finset.exists_mem_eq_sup _ hnonempty FreeMonoid.length
  refine ⟨w, hw, ?_, fun v hv => hmax ▸ Finset.le_sup hv⟩
  by_contra! hz
  apply hx (x.coeff 1)
  apply MonoidAlgebra.ext
  ext v
  by_cases hv : v = 1
  · subst v
    simp [scalar, singleOneRingHom]
  · have he : x.coeff v = 0 := by
      by_contra hne
      have hle : v.length ≤ w.length :=
        hmax ▸ Finset.le_sup (f := FreeMonoid.length) (Finsupp.mem_support_iff.mpr hne)
      exact hv (FreeMonoid.length_eq_zero.mp (by omega))
    simp [scalar, singleOneRingHom, he, Ne.symm hv]

lemma eval_nonscalar_ne_zero {K : Type} [Field K] (x : WordRing K)
    (hx : ∀ a : K, scalar K a ≠ x) (f : K[X]) (hf : f ≠ 0) :
    f.eval₂ (scalar K) x ≠ 0 := by
  obtain ⟨w, hwmem, hwpos, hw⟩ := exists_long_word x hx
  let n := f.natDegree
  have ep : f.eval₂ (scalar K) x =
      ∑ i ∈ Finset.range (n + 1), scalar K (f.coeff i) * x ^ i :=
    f.eval₂_eq_sum_range _ _
  have hcoeff : (f.eval₂ (scalar K) x).coeff (w ^ n) =
      f.leadingCoeff * (x.coeff w) ^ n := by
    rw [ep, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
    change (∑ i ∈ Finset.range (n + 1),
      (single 1 (f.coeff i) * x ^ i).coeff (w ^ n)) = _
    simp_rw [coeff_single_one_mul]
    rw [Finset.sum_eq_single_of_mem n (Finset.mem_range.mpr (Nat.lt_succ_self n))]
    · rw [leading_word_power hw, show f.coeff n = f.leadingCoeff from f.coeff_natDegree]
    · intro i hi hin
      have hlt : i < n := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ (Finset.mem_range.mp hi)) hin
      have hnz : (x ^ i).coeff (w ^ n) = 0 := by
        by_contra hne
        have hle := length_bound_power hw i (w ^ n) (Finsupp.mem_support_iff.mpr hne)
        rw [length_power] at hle
        exact (not_le_of_gt (Nat.mul_lt_mul_of_pos_right hlt hwpos)) hle
      rw [hnz, mul_zero]
  intro h
  rw [h, MonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hcoeff
  exact (mul_ne_zero (leadingCoeff_ne_zero.mpr hf)
    (pow_ne_zero _ (Finsupp.mem_support_iff.mp hwmem))) hcoeff.symm

def atoms : Formula → List ℤ[X]
  | .falsum => []
  | .vanishes f => [f]
  | .implies p q => atoms p ++ atoms q
  | .forallX p => atoms p

noncomputable def reducePoly (K : Type) [Ring K] (f : ℤ[X]) : K[X] := f.map (Int.castRingHom K)

lemma exists_avoiding {p : ℕ} [Fact p.Prime] (fs : List ℤ[X])
    (hp : (fs.map natDegree).sum < p) :
    ∃ x : ZMod p, ∀ f ∈ fs, reducePoly (ZMod p) f ≠ 0 →
      (reducePoly (ZMod p) f).eval x ≠ 0 := by
  classical
  let q (f : ℤ[X]) := if reducePoly (ZMod p) f = 0 then 1 else reducePoly (ZMod p) f
  have hq (f : ℤ[X]) : q f ≠ 0 ∧ (q f).natDegree ≤ f.natDegree := by
    unfold q
    split
    · simp
    · exact ⟨by assumption, natDegree_map_le⟩
  have prod_bound (ys : List ℤ[X]) :
      ((ys.map q).prod).natDegree ≤ (ys.map natDegree).sum := by
    induction ys with
    | nil => simp
    | cons f rest ih =>
      simp only [List.map_cons, List.prod_cons, List.sum_cons]
      exact natDegree_mul_le.trans (Nat.add_le_add (hq f).2 ih)
  have prod_nonzero (ys : List ℤ[X]) : (ys.map q).prod ≠ 0 := by
    induction ys with
    | nil => simp
    | cons f rest ih => simpa only [List.map_cons, List.prod_cons] using mul_ne_zero (hq f).1 ih
  obtain ⟨x, hx⟩ := exists_eval_ne_zero_of_natDegree_lt_card (fs.map q).prod
    (prod_nonzero fs) (by rw [Cardinal.mk_fintype, ZMod.card]; exact_mod_cast (prod_bound fs).trans_lt hp)
  refine ⟨x, fun f hf hne hfzero => hx ?_⟩
  have hdvd : q f ∣ (fs.map q).prod := List.dvd_prod (List.mem_map_of_mem hf)
  obtain ⟨g, hg⟩ := hdvd
  rw [hg, eval_mul, show q f = reducePoly (ZMod p) f from if_neg hne, hfzero, zero_mul]

lemma scalar_cast_comp (K : Type) [Ring K] :
    (scalar K).comp (Int.castRingHom K) = Int.castRingHom (WordRing K) := by
  ext n
  simp

lemma scalar_atom {K : Type} [Ring K] (a : K) (f : ℤ[X]) :
    f.eval₂ (Int.castRingHom K) a = 0 ↔
      f.eval₂ (Int.castRingHom (WordRing K)) (scalar K a) = 0 := by
  rw [← scalar_cast_comp, ← Polynomial.hom_eval₂]
  exact ⟨fun h => h ▸ map_zero _, fun h => (scalar_injective K) (h.trans (map_zero _).symm)⟩

lemma match_word {p : ℕ} [Fact p.Prime] (fs : List ℤ[X])
    (hp : (fs.map natDegree).sum < p) (y : WordRing (ZMod p)) :
    ∃ a : ZMod p, ∀ f ∈ fs, f.eval₂ (Int.castRingHom (ZMod p)) a = 0 ↔
      f.eval₂ (Int.castRingHom (WordRing (ZMod p))) y = 0 := by
  by_cases h : ∃ a : ZMod p, scalar (ZMod p) a = y
  · obtain ⟨a, rfl⟩ := h
    exact ⟨a, fun f _ => scalar_atom a f⟩
  · obtain ⟨a, ha⟩ := exists_avoiding fs hp
    refine ⟨a, fun f hf => ?_⟩
    rw [eval₂_eq_eval_map, ← scalar_cast_comp, ← Polynomial.eval₂_map]
    change (reducePoly (ZMod p) f).eval a = 0 ↔
      (reducePoly (ZMod p) f).eval₂ (scalar (ZMod p)) y = 0
    by_cases hzero : reducePoly (ZMod p) f = 0
    · simp [hzero]
    · exact ⟨fun hfa => (ha f hf hzero hfa).elim,
        fun hfy => (eval_nonscalar_ne_zero y (fun b hb => h ⟨b, hb⟩) _ hzero hfy).elim⟩

lemma formula_transfer {p : ℕ} [Fact p.Prime] (fs : List ℤ[X])
    (hp : (fs.map natDegree).sum < p) (f : Formula) (hf : atoms f ⊆ fs)
    (a : ZMod p) (y : WordRing (ZMod p))
    (hm : ∀ g ∈ fs, g.eval₂ (Int.castRingHom (ZMod p)) a = 0 ↔
      g.eval₂ (Int.castRingHom (WordRing (ZMod p))) y = 0) :
    f.Holds a ↔ f.Holds y := by
  induction f generalizing a y with
  | falsum => rfl
  | vanishes f => exact hm f (hf (by simp [atoms]))
  | implies f g ihf ihg =>
    exact imp_congr (ihf (fun _ hx => hf (List.mem_append_left _ hx)) a y hm)
      (ihg (fun _ hx => hf (List.mem_append_right _ hx)) a y hm)
  | forallX f ih =>
    change (∀ a : ZMod p, f.Holds a) ↔ ∀ y : WordRing (ZMod p), f.Holds y
    constructor
    · intro hall w
      obtain ⟨b, hb⟩ := match_word fs hp w
      exact (ih hf b w hb).mp (hall b)
    · intro hall b
      exact (ih hf b (scalar _ b) (fun g _ => scalar_atom b g)).mpr (hall (scalar _ b))

def disjunction (a b : Formula) : Formula :=
  .implies (.implies a .falsum) b

noncomputable def scalarList : ℕ → Formula
  | 0 => .falsum
  | n + 1 => disjunction (scalarList n) (.vanishes (X - C (n : ℤ)))

lemma scalarList_iff {R : Type} [Ring R] (n : ℕ) (x : R) :
    (scalarList n).Holds x ↔ ∃ i < n, x = (i : R) := by
  classical
  induction n with
  | zero => simp [scalarList, Formula.Holds]
  | succ n ih =>
    have he : (∃ i < n + 1, x = (i : R)) ↔ (∃ i < n, x = (i : R)) ∨ x = (n : R) := by
      constructor
      · rintro ⟨i, hi, rfl⟩
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hi' | rfl
        · exact Or.inl ⟨i, hi', rfl⟩
        · exact Or.inr rfl
      · rintro (⟨i, hi, rfl⟩ | rfl)
        · exact ⟨i, Nat.lt_succ_of_lt hi, rfl⟩
        · exact ⟨n, Nat.lt_succ_self n, rfl⟩
    rw [he]
    simp only [scalarList, disjunction, Formula.Holds, eval₂_sub, eval₂_X, eval₂_C,
      Int.coe_castRingHom, Int.cast_natCast, sub_eq_zero, ih]
    constructor
    · intro h
      by_cases hex : ∃ i < n, x = (i : R)
      · exact Or.inl hex
      · exact Or.inr (h hex)
    · rintro (hex | heq) hn
      · exact (hn hex).elim
      · exact heq

noncomputable def scalarSentence (n : ℕ) : Sentence := ⟨.forallX (scalarList n), trivial⟩

lemma scalarSentence_forces (n : ℕ) : ForcesCommutativity (scalarSentence n) := by
  intro R _ h x y
  obtain ⟨i, _, rfl⟩ := (scalarList_iff n x).mp (h x)
  obtain ⟨j, _, rfl⟩ := (scalarList_iff n y).mp (h y)
  rw [← Nat.cast_mul, ← Nat.cast_mul, Nat.mul_comm]

lemma zmod_holds_scalarSentence (p : ℕ) [Fact p.Prime] :
    (scalarSentence p).val.Holds (0 : ZMod p) := by
  intro x
  exact (scalarList_iff p x).mpr ⟨x.val, ZMod.val_lt x, (ZMod.natCast_zmod_val x).symm⟩

lemma wordRing_noncomm (K : Type) [Field K] :
    ∃ a b : WordRing K, a * b ≠ b * a := by
  let w := FreeMonoid.of false
  let v := FreeMonoid.of true
  refine ⟨single w 1, single v 1, ?_⟩
  rw [single_mul_single, single_mul_single, one_mul]
  have hne : v * w ≠ w * v := by
    intro h
    have ht := congrArg FreeMonoid.toList h
    simp [w, v, FreeMonoid.toList_mul, FreeMonoid.toList_of] at ht
  intro h
  have he := congrArg (fun z : WordRing K => z.coeff (w * v)) h
  simp [coeff_single, hne] at he

end OMA.X_mo_499500

open OMA.X_mo_499500 OMA.S_mo_499500

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_499500.main) := by
  rintro ⟨f, hf, hgreatest⟩
  obtain ⟨p, hp, hprime⟩ := Nat.exists_infinite_primes (((atoms f.val).map Polynomial.natDegree).sum + 1)
  let _ : Fact p.Prime := ⟨hprime⟩
  have hp' : ((atoms f.val).map Polynomial.natDegree).sum < p := by omega
  have hZ := hgreatest (scalarSentence p) (scalarSentence_forces p)
    (ZMod p) (zmod_holds_scalarSentence p)
  have hW : f.val.Holds (scalar (ZMod p) 0) :=
    (formula_transfer (atoms f.val) hp' f.val (fun _ h => h) 0 (scalar (ZMod p) 0)
      (fun g _ => scalar_atom 0 g)).mp hZ
  rw [map_zero] at hW
  obtain ⟨a, b, hab⟩ := wordRing_noncomm (ZMod p)
  exact hab (hf _ hW a b)
