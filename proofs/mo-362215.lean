import OMAStatements.S_mo_362215
import Mathlib

open OMA.S_mo_362215 Polynomial Filter Function
open scoped Topology

namespace GleasonProof

private theorem orbit_monic_degree (n : ℕ) :
    (criticalOrbit (n + 1)).Monic ∧ (criticalOrbit (n + 1)).natDegree = 2 ^ n := by
  induction n with
  | zero => simp [criticalOrbit]
  | succ n ih =>
    rw [criticalOrbit]
    have hdeg : (criticalOrbit (n + 1) ^ 2).natDegree = 2 ^ (n + 1) := by
      rw [natDegree_pow, ih.2, pow_succ, Nat.mul_comm]
    have hlt : (X : ℤ[X]).degree < (criticalOrbit (n + 1) ^ 2).degree := by
      rw [degree_X, degree_eq_natDegree (ih.1.pow 2).ne_zero, hdeg, ← Nat.cast_one, Nat.cast_lt]
      have : 0 < (2 : ℕ)^n := by positivity
      rw [pow_succ]
      omega
    exact ⟨(ih.1.pow 2).add_of_left hlt, by
      rw [add_comm, natDegree_add_eq_right_of_degree_lt hlt, hdeg]⟩

private theorem orbit_monic {n : ℕ} (hn : 0 < n) : (criticalOrbit n).Monic := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  exact (orbit_monic_degree k).1

private theorem orbit_deg {n : ℕ} (hn : 0 < n) : (criticalOrbit n).natDegree = 2 ^ (n-1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  simpa using (orbit_monic_degree k).2

private theorem orbit_deriv_mod_two (n : ℕ) :
    ((criticalOrbit (n+1)).map (Int.castRingHom (ZMod 2))).derivative = 1 := by
  rw [criticalOrbit, Polynomial.map_add, Polynomial.map_pow, map_X, derivative_add,
    derivative_pow, derivative_X]
  have : (2 : ZMod 2) = 0 := by decide
  simp [this]

/- The derivative reduces to one modulo two, so the integral resultant with the derivative is
   nonzero. -/
private theorem orbit_separable {n : ℕ} (hn : 0 < n) :
    (Polynomial.map (algebraMap ℤ ℂ) (criticalOrbit n)).Separable := by
  let p := criticalOrbit n
  let m := p.natDegree
  have hm := orbit_monic hn
  have hres : p.resultant p.derivative m (m-1) ≠ 0 := by
    intro he
    have hh := congrArg (Int.castRingHom (ZMod 2)) he
    rw [← resultant_map_map, map_zero, ← derivative_map] at hh
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    change ((criticalOrbit (k+1)).map _).resultant
      (((criticalOrbit (k+1)).map _).derivative) m (m-1) = 0 at hh
    rw [orbit_deriv_mod_two, resultant_one_right] at hh
    have hc : ((criticalOrbit (k+1)).map (Int.castRingHom (ZMod 2))).coeff
        (criticalOrbit (k+1)).natDegree = 1 := by
      rw [← hm.natDegree_map (Int.castRingHom (ZMod 2)), coeff_natDegree]
      exact (hm.map _).leadingCoeff
    dsimp [m, p] at hh
    rw [hc, one_pow] at hh
    exact one_ne_zero hh
  have hnon : (Polynomial.map (algebraMap ℤ ℂ) p).resultant (Polynomial.map (algebraMap ℤ ℂ) p).derivative m (m-1) ≠ 0 := by
    rw [derivative_map, resultant_map_map]
    simpa only [map_zero] using
      (show Function.Injective (algebraMap ℤ ℂ) from Int.cast_injective).ne hres
  rw [separable_def]
  apply (isUnit_resultant_iff_isCoprime (hm.map _)).mp
  rw [isUnit_iff_ne_zero]
  rw [natDegree_derivative, (hm.natDegree_map (algebraMap ℤ ℂ))]
  exact hnon

private theorem eval_iteration {R : Type*} [CommRing R] (f : ℤ →+* R)
    (c : R) (n : ℕ) :
    ((criticalOrbit n).map f).eval c = (fun z : R => z^2+c)^[n] 0 := by
  induction n with
  | zero => simp [criticalOrbit]
  | succ n ih =>
    rw [criticalOrbit, Polynomial.map_add, Polynomial.map_pow, map_X,
      eval_add, eval_pow, eval_X, ih, Function.iterate_succ_apply']

private noncomputable def period (c : ℂ) : ℕ :=
  minimalPeriod (fun z : ℂ => z^2+c) 0

private theorem mem_orbit_roots {n : ℕ} (hn : 0 < n) (c : ℂ) :
    c ∈ (Polynomial.map (algebraMap ℤ ℂ) (criticalOrbit n)).roots ↔ period c ∣ n := by
  rw [mem_roots ((orbit_monic hn).map _).ne_zero, IsRoot.def, eval_iteration]
  exact isPeriodicPt_iff_minimalPeriod_dvd


private noncomputable def orbitRoots (n : ℕ) : Finset ℂ :=
  (Polynomial.map (algebraMap ℤ ℂ) (criticalOrbit n)).roots.toFinset

private noncomputable def exactRoots (n : ℕ) : Finset ℂ :=
  (orbitRoots n).filter (fun c => period c = n)

private noncomputable def exactPoly (n : ℕ) : ℂ[X] :=
  ∏ c ∈ exactRoots n, (X - C c)

private theorem mem_exactRoots {n : ℕ} (hn : 0 < n) (c : ℂ) :
    c ∈ exactRoots n ↔ period c = n := by
  simp only [exactRoots, Finset.mem_filter, orbitRoots, Multiset.mem_toFinset, mem_orbit_roots hn]
  exact ⟨And.right, fun h => ⟨h ▸ dvd_rfl, h⟩⟩

/- The roots of the orbit polynomial are simple and partition according to their least return
   periods. -/
private theorem exact_factorization {n : ℕ} (hn : 0 < n) :
    (∏ d ∈ n.divisors, exactPoly d) = Polynomial.map (algebraMap ℤ ℂ) (criticalOrbit n) := by
  classical
  have hdvd : ∀ c ∈ orbitRoots n, period c ∣ n := fun c h =>
    (mem_orbit_roots hn c).mp (Multiset.mem_toFinset.mp h)
  have hfib : ∀ d ∈ n.divisors, (orbitRoots n).filter (fun c => period c = d) = exactRoots d := by
    intro d hd
    have hg := Nat.dvd_of_mem_divisors hd
    have hpos := Nat.pos_of_dvd_of_pos hg hn
    ext c
    simp only [Finset.mem_filter, orbitRoots, Multiset.mem_toFinset,
      mem_orbit_roots hn, mem_exactRoots hpos]
    exact ⟨And.right, fun h => ⟨h.symm ▸ hg, h⟩⟩
  calc
    _ = ∏ d ∈ n.divisors, ∏ c ∈ (orbitRoots n).filter (fun c => period c = d), (X - C c) :=
      Finset.prod_congr rfl fun d hd => by rw [hfib d hd, exactPoly]
    _ = ∏ c ∈ orbitRoots n, (X - C c) :=
      Finset.prod_fiberwise_of_maps_to
        (fun c hc => Nat.mem_divisors.mpr ⟨hdvd c hc, hn.ne'⟩) _
    _ = Polynomial.map (algebraMap ℤ ℂ) (criticalOrbit n) := by
      conv_rhs => rw [show Polynomial.map (algebraMap ℤ ℂ) (criticalOrbit n) = _ from
        (IsAlgClosed.splits _).eq_prod_roots_of_monic ((orbit_monic hn).map (algebraMap ℤ ℂ))]
      simp only [orbitRoots, Finset.prod, Multiset.toFinset_val, (nodup_roots (orbit_separable hn)).dedup]

/- Division by the monic product for the proper divisors gives integral coefficients at the next
   period. -/
private theorem exists_exact_int (n : ℕ) :
    n = 0 ∨ ∃ p : ℤ[X], p.Monic ∧ Polynomial.map (algebraMap ℤ ℂ) p = exactPoly n := by
  classical
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n = 0
    · exact Or.inl hn
    right
    have hn' := Nat.pos_of_ne_zero hn
    let s := n.divisors.erase n
    have hs (d : ℕ) (hd : d ∈ s) : 0 < d ∧ d < n := by
      have h := Finset.mem_erase.mp hd
      have hdvd := Nat.dvd_of_mem_divisors h.2
      exact ⟨Nat.pos_of_dvd_of_pos hdvd hn', lt_of_le_of_ne (Nat.le_of_dvd hn' hdvd) h.1⟩
    have hex (d : ℕ) (hd : d ∈ s) : ∃ p : ℤ[X], p.Monic ∧ Polynomial.map (algebraMap ℤ ℂ) p = exactPoly d :=
      (ih d (hs d hd).2).resolve_left (hs d hd).1.ne'
    let h (d : ℕ) : ℤ[X] := if hd : d ∈ s then (hex d hd).choose else 1
    let q := ∏ d ∈ s, h d
    have hm : q.Monic := monic_prod_of_monic _ _ fun d hd => by simpa [h, hd] using (hex d hd).choose_spec.1
    have hmap : Polynomial.map (algebraMap ℤ ℂ) q = ∏ d ∈ s, exactPoly d := by
      rw [show Polynomial.map (algebraMap ℤ ℂ) q = ∏ d ∈ s, Polynomial.map (algebraMap ℤ ℂ) (h d) from map_prod (mapRingHom _) _ _]
      exact Finset.prod_congr rfl fun d hd => by simpa [h, hd] using (hex d hd).choose_spec.2
    have heq : Polynomial.map (algebraMap ℤ ℂ) q * exactPoly n = Polynomial.map (algebraMap ℤ ℂ) (criticalOrbit n) := by
      rw [hmap, Finset.prod_erase_mul _ _ (Nat.mem_divisors.mpr ⟨dvd_rfl, hn⟩),
        exact_factorization hn']
    have hdvd : q ∣ criticalOrbit n :=
      (map_dvd_map _ (Int.cast_injective (α := ℂ)) hm).mp ⟨_, heq.symm⟩
    obtain ⟨p, hp⟩ := hdvd
    refine ⟨p, hm.of_mul_monic_left (hp ▸ orbit_monic hn'), ?_⟩
    apply mul_left_cancel₀ (hm.map (algebraMap ℤ ℂ)).ne_zero
    rw [heq, ← Polynomial.map_mul, ← hp]

private theorem exists_gleason :
    ∃ G : ℕ → ℤ[X], IsGleasonSequence G ∧ ∀ n : ℕ, 0 < n → Polynomial.map (algebraMap ℤ ℂ) (G n) = exactPoly n := by
  classical
  let G (n : ℕ) : ℤ[X] := if hn : 0 < n then ((exists_exact_int n).resolve_left hn.ne').choose else 1
  have hG (n : ℕ) (hn : 0 < n) : (G n).Monic ∧ Polynomial.map (algebraMap ℤ ℂ) (G n) = exactPoly n := by
    simpa [G, hn] using ((exists_exact_int n).resolve_left hn.ne').choose_spec
  refine ⟨G, ⟨by simp [G], fun n hn => ⟨(hG n hn).1, ?_⟩⟩, fun n hn => (hG n hn).2⟩
  apply map_injective (algebraMap ℤ ℂ) (Int.cast_injective (α := ℂ))
  rw [show Polynomial.map (algebraMap ℤ ℂ) (∏ d ∈ n.divisors, G d) = ∏ d ∈ n.divisors, Polynomial.map (algebraMap ℤ ℂ) (G d)
    from map_prod (mapRingHom _) _ _]
  rw [← exact_factorization hn]
  exact Finset.prod_congr rfl fun d hd => (hG d (Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors hd) hn)).2


private theorem complex_resultant {p q : ℤ[X]} (hp : p.Monic) {n : ℕ}
    (hn : (Polynomial.map (algebraMap ℤ ℂ) q).natDegree ≤ n) :
    ((p.resultant q p.natDegree n : ℤ) : ℂ) =
      ((Polynomial.map (algebraMap ℤ ℂ) p).roots.map (Polynomial.map (algebraMap ℤ ℂ) q).eval).prod := by
  change (algebraMap ℤ ℂ) _ = _
  rw [← resultant_map_map, ← hp.natDegree_map (algebraMap ℤ ℂ)]
  rw [resultant_eq_prod_eval _ _ _ hn (IsAlgClosed.splits _)]
  rw [(hp.map (algebraMap ℤ ℂ)).leadingCoeff, one_pow, one_mul]

private theorem abs_discr_roots {p : ℤ[X]} (hp : p.Monic) :
    |(p.discr : ℝ)| = ((Polynomial.map (algebraMap ℤ ℂ) p).roots.map fun c =>
      ‖(Polynomial.map (algebraMap ℤ ℂ) p).derivative.eval c‖).prod := by
  by_cases hd : p.natDegree = 0
  · obtain rfl := hp.natDegree_eq_zero.mp hd
    have h : (1 : ℤ[X]).discr = 1 := discr_C 1
    simp [h]
  have hres := complex_resultant (q := p.derivative) hp
    (n := p.natDegree - 1) (natDegree_map_le.trans (natDegree_derivative_le p))
  rw [resultant_deriv (natDegree_pos_iff_degree_pos.mp (Nat.pos_of_ne_zero hd)),
    hp.leadingCoeff, mul_one, ← derivative_map] at hres
  have he := congrArg (fun z : ℂ => ‖z‖) hres
  have hnorm (s : Multiset ℂ) : ‖s.prod‖ = (s.map (fun x => ‖x‖)).prod :=
    map_multiset_prod (normHom : ℂ →*₀ ℝ) s
  simpa only [Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, norm_mul, norm_pow,
    norm_neg, norm_one, one_pow, one_mul, hnorm, Multiset.map_map, Function.comp_apply,
    Complex.norm_intCast] using he

private theorem discr_ne_zero_of_separable {p : ℤ[X]} (hp : p.Monic)
    (hs : (Polynomial.map (algebraMap ℤ ℂ) p).Separable) : p.discr ≠ 0 := by
  rw [← Int.cast_ne_zero (α := ℝ), ← abs_ne_zero, abs_discr_roots hp]
  classical
  apply Multiset.prod_ne_zero
  intro hy
  obtain ⟨x, hx, hzero⟩ := Multiset.mem_map.mp hy
  have hz : (Polynomial.map (algebraMap ℤ ℂ) p).derivative.eval x = 0 := norm_eq_zero.mp hzero
  obtain ⟨a, b, hab⟩ := (separable_def' _).mp hs
  have he := congrArg (Polynomial.eval x) hab
  have hroot := (mem_roots ((hp.map _).ne_zero)).mp hx
  change (Polynomial.map (algebraMap ℤ ℂ) p).eval x = 0 at hroot
  simp only [eval_add, eval_mul, hroot, hz, mul_zero, add_zero, eval_one, zero_ne_one] at he

/- The cross terms in the derivative products are absolute values of nonzero integral resultants. -/
private theorem abs_discr_mul_ge {p q : ℤ[X]} (hp : p.Monic) (hq : q.Monic)
    (hs : (Polynomial.map (algebraMap ℤ ℂ) (p*q)).Separable) :
    |(p.discr : ℝ)| * |(q.discr : ℝ)| ≤ |((p*q).discr : ℝ)| := by
  have hpc := hp.map (algebraMap ℤ ℂ)
  have hqc := hq.map (algebraMap ℤ ℂ)
  have hpq : IsCoprime (Polynomial.map (algebraMap ℤ ℂ) p) (Polynomial.map (algebraMap ℤ ℂ) q) := by
    rw [Polynomial.map_mul] at hs
    exact Separable.isCoprime hs
  have hab (f g : ℤ[X]) (hf : f.Monic) (hfg : IsCoprime (Polynomial.map (algebraMap ℤ ℂ) f) (Polynomial.map (algebraMap ℤ ℂ) g)) :
      (1 : ℝ) ≤ ((Polynomial.map (algebraMap ℤ ℂ) f).roots.map fun c => ‖(Polynomial.map (algebraMap ℤ ℂ) g).eval c‖).prod := by
    let r := f.resultant g
    have hh := complex_resultant (q := g) hf (n := g.natDegree) natDegree_map_le
    have hr : r ≠ 0 := by
      intro hz
      have h := (isUnit_resultant_iff_isCoprime (hf.map _)).mpr hfg
      rw [isUnit_iff_ne_zero, hf.natDegree_map _, natDegree_map_eq_of_injective
        (Int.cast_injective (α := ℂ)), resultant_map_map] at h
      exact h (by change (algebraMap ℤ ℂ) r = 0; rw [hz, map_zero])
    have he := congrArg (fun z : ℂ => ‖z‖) hh
    have hnorm (s : Multiset ℂ) : ‖s.prod‖ = (s.map (fun x => ‖x‖)).prod :=
      map_multiset_prod (normHom : ℂ →*₀ ℝ) s
    rw [hnorm, Multiset.map_map, Complex.norm_intCast] at he
    simp only [Function.comp_apply] at he
    rw [← he]
    exact_mod_cast Int.one_le_abs hr
  rw [abs_discr_roots hp, abs_discr_roots hq, abs_discr_roots (hp.mul hq)]
  rw [Polynomial.map_mul, roots_mul (hpc.mul hqc).ne_zero,
    Multiset.map_add, Multiset.prod_add, derivative_mul]
  have ha :
      ((Polynomial.map (algebraMap ℤ ℂ) p).roots.map fun c =>
        ‖(derivative (Polynomial.map (algebraMap ℤ ℂ) p) * Polynomial.map (algebraMap ℤ ℂ) q +
           Polynomial.map (algebraMap ℤ ℂ) p * derivative (Polynomial.map (algebraMap ℤ ℂ) q)).eval c‖).prod =
        ((Polynomial.map (algebraMap ℤ ℂ) p).roots.map fun c => ‖(Polynomial.map (algebraMap ℤ ℂ) p).derivative.eval c‖).prod *
        ((Polynomial.map (algebraMap ℤ ℂ) p).roots.map fun c => ‖(Polynomial.map (algebraMap ℤ ℂ) q).eval c‖).prod := by
    rw [← Multiset.prod_map_mul]
    congr 1
    apply Multiset.map_congr rfl
    intro x hx
    have hr : (Polynomial.map (algebraMap ℤ ℂ) p).eval x = 0 := (mem_roots hpc.ne_zero).mp hx
    simp only [eval_add, eval_mul, hr, zero_mul, add_zero, norm_mul]
  have hb :
      ((Polynomial.map (algebraMap ℤ ℂ) q).roots.map fun c =>
        ‖(derivative (Polynomial.map (algebraMap ℤ ℂ) p) * Polynomial.map (algebraMap ℤ ℂ) q +
           Polynomial.map (algebraMap ℤ ℂ) p * derivative (Polynomial.map (algebraMap ℤ ℂ) q)).eval c‖).prod =
        ((Polynomial.map (algebraMap ℤ ℂ) q).roots.map fun c => ‖(Polynomial.map (algebraMap ℤ ℂ) q).derivative.eval c‖).prod *
        ((Polynomial.map (algebraMap ℤ ℂ) q).roots.map fun c => ‖(Polynomial.map (algebraMap ℤ ℂ) p).eval c‖).prod := by
    rw [← Multiset.prod_map_mul]
    congr 1
    apply Multiset.map_congr rfl
    intro x hx
    have hr : (Polynomial.map (algebraMap ℤ ℂ) q).eval x = 0 := (mem_roots hqc.ne_zero).mp hx
    simp only [eval_add, eval_mul, hr, zero_mul, zero_add, norm_mul, mul_comm]
  rw [ha, hb, mul_mul_mul_comm]
  conv_lhs => rw [← mul_one (_ * _)]
  exact mul_le_mul_of_nonneg_left (one_le_mul_of_one_le_of_one_le (hab p q hp hpq)
    (hab q p hq hpq.symm)) (mul_nonneg (Multiset.prod_map_nonneg (fun _ _ => norm_nonneg _))
    (Multiset.prod_map_nonneg (fun _ _ => norm_nonneg _)))


private theorem orbit_dvd {G : ℕ → ℤ[X]} (hG : IsGleasonSequence G) {n : ℕ} (hn : 0 < n) :
    G n ∣ criticalOrbit n := by
  rw [← (hG.2 n hn).2]
  exact Finset.dvd_prod_of_mem _ (Nat.mem_divisors.mpr ⟨dvd_rfl, hn.ne'⟩)

private theorem gleason_separable {G : ℕ → ℤ[X]} (hG : IsGleasonSequence G) {n : ℕ}
    (hn : 0 < n) : (Polynomial.map (algebraMap ℤ ℂ) (G n)).Separable :=
  (orbit_separable hn).of_dvd (map_dvd (mapRingHom (algebraMap ℤ ℂ)) (orbit_dvd hG hn))

/- When the parameter lies outside the disk of radius two, every positive iterate has norm at least
   that of the parameter. -/
private theorem norm_le_two_of_orbit_root {n : ℕ} (hn : 0 < n) {c : ℂ}
    (hc : (Polynomial.map (algebraMap ℤ ℂ) (criticalOrbit n)).eval c = 0) : ‖c‖ ≤ 2 := by
  by_contra! h
  let f (z : ℂ) := z ^ 2 + c
  have hstep {z : ℂ} (hz : ‖c‖ ≤ ‖z‖) : ‖c‖ ≤ ‖f z‖ := by
    have hh := norm_sub_le (z ^ 2 + c) c
    rw [add_sub_cancel_right, norm_pow] at hh
    change ‖c‖ ≤ ‖z ^ 2 + c‖
    have hz2 : 2 ≤ ‖z‖ := h.le.trans hz
    nlinarith [mul_nonneg (sub_nonneg.mpr hz2) (norm_nonneg z)]
  have he (k : ℕ) : ‖c‖ ≤ ‖f^[k+1] 0‖ := by
    induction k with
    | zero => simp [f]
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact hstep ih
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [eval_iteration] at hc
  change f^[k+1] 0 = 0 at hc
  specialize he k
  rw [hc, norm_zero] at he
  linarith

private theorem abs_discr_upper {p : ℤ[X]} (hp : p.Monic)
    (h : ∀ c ∈ (Polynomial.map (algebraMap ℤ ℂ) p).roots, ‖c‖ ≤ 2) :
    |(p.discr : ℝ)| ≤ 4 ^ (p.natDegree ^ 2) := by
  classical
  have hm := hp.map (algebraMap ℤ ℂ)
  have hs := IsAlgClosed.splits (Polynomial.map (algebraMap ℤ ℂ) p)
  have hcard : (Polynomial.map (algebraMap ℤ ℂ) p).roots.card = p.natDegree :=
    hs.natDegree_eq_card_roots.symm.trans (hp.natDegree_map _)
  rw [abs_discr_roots hp, pow_two, pow_mul]
  have hder (c : ℂ) (hc : c ∈ (Polynomial.map (algebraMap ℤ ℂ) p).roots) :
      ‖(Polynomial.map (algebraMap ℤ ℂ) p).derivative.eval c‖ ≤ (4 : ℝ) ^ p.natDegree := by
    rw [hs.eval_root_derivative hm hc]
    let s := (Polynomial.map (algebraMap ℤ ℂ) p).roots.erase c
    have hnorm : ‖(s.map (c - ·)).prod‖ = (s.map (fun x => ‖c - x‖)).prod := by
      simpa only [Multiset.map_map, Function.comp_apply] using
        (show ‖(s.map (c - ·)).prod‖ = ((s.map (c - ·)).map (fun x => ‖x‖)).prod from
          map_multiset_prod (normHom : ℂ →*₀ ℝ) _)
    rw [hnorm]
    calc
      _ ≤ (s.map (fun _ => (4 : ℝ))).prod :=
        Multiset.prod_map_le_prod_map₀ _ _ (fun _ _ => norm_nonneg _) fun x hx =>
          (norm_sub_le c x).trans (by linarith [h c hc, h x (Multiset.mem_of_mem_erase hx)])
      _ = 4 ^ s.card := by simp
      _ ≤ 4 ^ p.natDegree := by
        exact pow_le_pow_right₀ (by norm_num)
          ((Multiset.card_le_card (Multiset.erase_le c _)).trans hcard.le)
  calc
    _ ≤ ((Polynomial.map (algebraMap ℤ ℂ) p).roots.map (fun _ => (4 : ℝ) ^ p.natDegree)).prod :=
      Multiset.prod_map_le_prod_map₀ _ _ (fun _ _ => norm_nonneg _) hder
    _ = _ := by rw [Multiset.map_const', Multiset.prod_replicate, hcard]

private theorem gleason_degree_le {G : ℕ → ℤ[X]} (hG : IsGleasonSequence G)
    {n : ℕ} (hn : 0 < n) : (G n).natDegree ≤ 2 ^ (n-1) := by
  rw [← orbit_deg hn]
  exact natDegree_le_of_dvd (orbit_dvd hG hn) (orbit_monic hn).ne_zero

private theorem gleason_log_upper {G : ℕ → ℤ[X]} (hG : IsGleasonSequence G)
    {n : ℕ} (hn : 0 < n) : logDiscriminant (G n) ≤ Real.log 4 * (4 : ℝ)^n := by
  have hm := (hG.2 n hn).1
  have hroot (c : ℂ) (hc : c ∈ (Polynomial.map (algebraMap ℤ ℂ) (G n)).roots) : ‖c‖ ≤ 2 := by
    apply norm_le_two_of_orbit_root hn
    obtain ⟨q, hq⟩ := orbit_dvd hG hn
    have he := (mem_roots (hm.map (algebraMap ℤ ℂ)).ne_zero).mp hc
    change (Polynomial.map (algebraMap ℤ ℂ) (G n)).eval c = 0 at he
    rw [hq, Polynomial.map_mul, eval_mul, he, zero_mul]
  have hp := discr_ne_zero_of_separable hm (gleason_separable hG hn)
  have hpos : 0 < |((G n).discr : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hp)
  unfold logDiscriminant
  refine (Real.log_le_log hpos (abs_discr_upper hm hroot)).trans ?_
  rw [Real.log_pow, mul_comm]
  gcongr
  have hdeg : (G n).natDegree ≤ 2 ^ n := (gleason_degree_le hG hn).trans (pow_le_pow_right₀ (by decide : (1 : ℕ) ≤ 2) (Nat.sub_le n 1))
  calc
    (((G n).natDegree ^ 2 : ℕ) : ℝ) ≤ (((2 ^ n) ^ 2 : ℕ) : ℝ) := by exact_mod_cast Nat.pow_le_pow_left hdeg 2
    _ = (4 : ℝ) ^ n := by push_cast; rw [← pow_mul, mul_comm, pow_mul]; norm_num


open scoped NumberField Matrix

/- The power basis consists of algebraic integers, so its discriminant is the field discriminant
   times an integral square. -/
private theorem abs_field_discr_le {K : Type*} [Field K] [NumberField K]
    (pb : PowerBasis ℚ K) (hi : IsIntegral ℤ pb.gen) :
    |(NumberField.discr K : ℝ)| ≤ |(Algebra.discr ℚ pb.basis : ℝ)| := by
  classical
  let b₀ := NumberField.integralBasis K
  let e := b₀.indexEquiv pb.basis
  let b := b₀.reindex e
  have intCoeff (i j : Fin pb.dim) :
      ∃ z : ℤ, (z : ℚ) = (b.toMatrix pb.basis i j) := by
    let x : 𝓞 K := ⟨pb.gen ^ (j : ℕ), hi.pow _⟩
    refine ⟨((NumberField.RingOfIntegers.basis K).repr x (e.symm i)), ?_⟩
    rw [Module.Basis.toMatrix_apply, Module.Basis.repr_reindex, Finsupp.mapDomain_equiv_apply, PowerBasis.coe_basis]
    exact (NumberField.integralBasis_repr_apply K x (e.symm i)).symm
  choose z hz using intCoeff
  let P : Matrix (Fin pb.dim) (Fin pb.dim) ℤ := z
  have hmap : P.map (Int.castRingHom ℚ) = b.toMatrix pb.basis := by
    ext i j
    exact hz i j
  have hmatrix := Algebra.discr_of_matrix_vecMul (A := ℚ) b (b.toMatrix pb.basis)
  rw [b.toMatrix_map_vecMul] at hmatrix
  have hb : Algebra.discr ℚ b = (NumberField.discr K : ℚ) := by
    rw [NumberField.coe_discr, show b = b₀.reindex e from rfl, Module.Basis.coe_reindex,
      Algebra.discr_reindex]
  have hdet : (P.map (Int.castRingHom ℚ)).det = (P.det : ℚ) :=
    ((Int.castRingHom ℚ).map_det P).symm
  rw [hb, ← hmap, hdet] at hmatrix
  have hd : P.det ≠ 0 := by
    intro he
    rw [he, Int.cast_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_mul] at hmatrix
    exact Algebra.discr_not_zero_of_basis ℚ pb.basis hmatrix
  have he := congrArg (fun x : ℚ => (x : ℝ)) hmatrix
  simp only [Rat.cast_mul, Rat.cast_pow, Rat.cast_intCast] at he
  rw [he, abs_mul, abs_pow]
  conv_lhs => rw [← one_mul |(NumberField.discr K : ℝ)|]
  exact mul_le_mul_of_nonneg_right
    (one_le_pow₀ (by exact_mod_cast Int.one_le_abs hd)) (abs_nonneg _)

/- Minkowski’s bound gives an exponential lower bound in the degree of each irreducible factor. -/
private theorem abs_irred_discr_ge {p : ℤ[X]} (hp : p.Monic) (hi : Irreducible p)
    (hd : 1 < p.natDegree) : (3 / 2 : ℝ) ^ p.natDegree ≤ |(p.discr : ℝ)| := by
  classical
  let f := p.map (algebraMap ℤ ℚ)
  have hfm : f.Monic := hp.map _
  have hfi : Irreducible f := (hp.irreducible_iff_irreducible_map_fraction_map).mp hi
  let : Fact (Irreducible f) := ⟨hfi⟩
  let K := AdjoinRoot f
  let pb : PowerBasis ℚ K := AdjoinRoot.powerBasis hfm.ne_zero
  let : FiniteDimensional ℚ K := pb.finite
  let : NumberField K := {}
  have hmin : minpoly ℚ pb.gen = f := AdjoinRoot.minpoly_powerBasis_gen_of_monic hfm
  have hdeg : Module.finrank ℚ K = p.natDegree :=
    pb.finrank.trans (hp.natDegree_map _)
  have hint : IsIntegral ℤ pb.gen := by
    refine ⟨p, hp, ?_⟩
    have hh := minpoly.aeval ℚ pb.gen
    rw [hmin] at hh
    change (aeval pb.gen) (p.map (algebraMap ℤ ℚ)) = 0 at hh
    change (aeval pb.gen) p = 0
    rw [← aeval_map_algebraMap (A := ℚ)]
    exact hh
  have hfield : |(NumberField.discr K : ℝ)| ≤ |(Algebra.discr ℚ pb.basis : ℝ)| :=
    abs_field_discr_le pb hint
  have hmap : f.map (algebraMap ℚ ℂ) = Polynomial.map (algebraMap ℤ ℂ) p := by
    rw [show f = p.map (algebraMap ℤ ℚ) from rfl, Polynomial.map_map, IsScalarTower.algebraMap_eq ℤ ℚ ℂ]
  have hnorm :
      (algebraMap ℚ ℂ) (Algebra.norm ℚ (aeval pb.gen f.derivative)) =
        ((Polynomial.map (algebraMap ℤ ℂ) p).roots.map (Polynomial.map (algebraMap ℤ ℂ) p).derivative.eval).prod := by
    rw [Algebra.norm_eq_prod_embeddings (L := K) ℚ ℂ]
    let equiv : (K →ₐ[ℚ] ℂ) ≃ {x : ℂ // x ∈ (minpoly ℚ pb.gen).aroots ℂ} := pb.liftEquiv'
    rw [Fintype.prod_equiv equiv (fun σ => σ (aeval pb.gen f.derivative))
      (fun x => (Polynomial.map (algebraMap ℤ ℂ) p).derivative.eval x.val)]
    · rw [Finset.prod_mem_multiset _ _ (fun x : ℂ => (Polynomial.map (algebraMap ℤ ℂ) p).derivative.eval x) (fun _ => rfl)]
      rw [show (minpoly ℚ pb.gen).aroots ℂ = (Polynomial.map (algebraMap ℤ ℂ) p).roots by rw [hmin, aroots_def, hmap]]
      have hnd : (Polynomial.map (algebraMap ℤ ℂ) p).roots.Nodup := by
        rw [← hmap]
        exact nodup_roots ((PerfectField.separable_of_irreducible hfi).map)
      rw [Finset.prod_eq_multiset_prod, Multiset.toFinset_val, hnd.dedup]
    · intro σ
      rw [← aeval_algHom_apply, ← eval_map_algebraMap, ← derivative_map, hmap]
      rfl
  have he : |(Algebra.discr ℚ pb.basis : ℝ)| = |(p.discr : ℝ)| := by
    rw [Algebra.discr_powerBasis_eq_norm, hmin, Rat.cast_mul, abs_mul, Rat.cast_pow,
      Rat.cast_neg, Rat.cast_one, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_discr_roots hp]
    have hn (s : Multiset ℂ) : ‖s.prod‖ = (s.map (fun x => ‖x‖)).prod :=
      map_multiset_prod (normHom : ℂ →*₀ ℝ) s
    have hh := congrArg (fun z : ℂ => ‖z‖) hnorm
    change ‖((Algebra.norm ℚ (aeval pb.gen f.derivative)) : ℂ)‖ = _ at hh
    simpa only [Complex.norm_ratCast, hn, Multiset.map_map, Function.comp_apply] using hh
  have hM := NumberField.abs_discr_ge (K := K) (hdeg ▸ hd)
  rw [hdeg, Int.cast_abs] at hM
  have hb : (3 / 2 : ℝ) ^ p.natDegree ≤ (4 / 9 : ℝ) * (3 * Real.pi / 4) ^ p.natDegree := by
    have hπ : (9 / 4 : ℝ) ≤ 3 * Real.pi / 4 := by linarith [Real.pi_gt_three]
    have hpow : (3 / 2 : ℝ) ^ 2 ≤ (3 / 2 : ℝ) ^ p.natDegree :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have hpow' : (3 / 2 : ℝ) ^ p.natDegree ≤ (4 / 9 : ℝ) * ((3 / 2 : ℝ)^p.natDegree)^2 := by
      have hh : (1 : ℝ) ≤ (4 / 9 : ℝ) * (3 / 2 : ℝ) ^ p.natDegree := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_right hh (show 0 ≤ (3 / 2 : ℝ) ^ p.natDegree by positivity)]
    refine hpow'.trans ?_
    rw [← pow_mul, mul_comm p.natDegree 2, pow_mul]
    norm_num
    gcongr
  exact hb.trans (hM.trans (hfield.trans_eq he))


private theorem abs_discr_lower_of_no_integer_root (p : ℤ[X]) (hp : p.Monic)
    (hs : (Polynomial.map (algebraMap ℤ ℂ) p).Separable) (hr : ∀ a : ℤ, p.eval a ≠ 0) :
    (3 / 2 : ℝ) ^ p.natDegree ≤ |(p.discr : ℝ)| := by
  generalize he : p.natDegree = d
  induction d using Nat.strong_induction_on generalizing p with
  | h d ih =>
    by_cases h0 : d = 0
    · obtain rfl := hp.natDegree_eq_zero.mp (he.trans h0)
      have hd : (1 : ℤ[X]).discr = 1 := discr_C 1
      norm_num [hd, h0]
    have hp1 : p ≠ 1 := by
      intro hh
      simp [hh] at he
      exact h0 he.symm
    by_cases hpi : Irreducible p
    · rw [← he]
      apply abs_irred_discr_ge hp hpi
      by_contra! h
      have hh : p.natDegree = 1 := by omega
      have hd : p.degree = 1 := (degree_eq_iff_natDegree_eq_of_pos Nat.one_pos).mpr hh
      have hp' : p = X + C (p.coeff 0) := by
        simpa only [hp.leadingCoeff, C_1, one_mul] using eq_X_add_C_of_degree_eq_one hd
      apply hr (-(p.coeff 0))
      calc
        _ = Polynomial.eval (-(p.coeff 0)) (X + C (p.coeff 0)) :=
          congrArg (Polynomial.eval (-(p.coeff 0))) hp'
        _ = 0 := by simp
    · rw [irreducible_of_monic hp hp1] at hpi
      push Not at hpi
      obtain ⟨f, g, hf, hg, rfl, hf1, hg1⟩ := hpi
      have hfpos : 0 < f.natDegree := Nat.pos_of_ne_zero (fun h => hf1 (hf.natDegree_eq_zero.mp h))
      have hgpos : 0 < g.natDegree := Nat.pos_of_ne_zero (fun h => hg1 (hg.natDegree_eq_zero.mp h))
      have hsum : d = f.natDegree + g.natDegree := he.symm.trans (hf.natDegree_mul hg)
      have ha : (Polynomial.map (algebraMap ℤ ℂ) f).Separable := hs.of_dvd
        (map_dvd (mapRingHom (algebraMap ℤ ℂ)) (dvd_mul_right f g))
      have hb : (Polynomial.map (algebraMap ℤ ℂ) g).Separable := hs.of_dvd
        (map_dvd (mapRingHom (algebraMap ℤ ℂ)) (dvd_mul_left g f))
      have hra (a : ℤ) : f.eval a ≠ 0 := by
        intro h
        exact hr a (by rw [eval_mul, h, zero_mul])
      have hrb (a : ℤ) : g.eval a ≠ 0 := by
        intro h
        exact hr a (by rw [eval_mul, h, mul_zero])
      rw [hsum, pow_add]
      exact (mul_le_mul (ih _ (by omega) f hf ha hra rfl) (ih _ (by omega) g hg hb hrb rfl)
        (by positivity) (abs_nonneg _)).trans (abs_discr_mul_ge hf hg hs)

/- The parameters zero and minus one have periods one and two, and the other integers never return
   to zero. -/
private theorem no_integer_root {G : ℕ → ℤ[X]} (hG : IsGleasonSequence G)
    (hex : ∀ n : ℕ, 0 < n → Polynomial.map (algebraMap ℤ ℂ) (G n) = exactPoly n)
    {n : ℕ} (hn : 3 ≤ n) (a : ℤ) : (G n).eval a ≠ 0 := by
  have hn' : 0 < n := by omega
  intro h
  have hc : (Polynomial.map (algebraMap ℤ ℂ) (G n)).eval (a : ℂ) = 0 := by
    change (Polynomial.map (algebraMap ℤ ℂ) (G n)).eval ((algebraMap ℤ ℂ) a) = 0
    rw [eval_map_apply, h, map_zero]
  have hroot := (mem_roots (((hG.2 n hn').1).map (algebraMap ℤ ℂ)).ne_zero).mpr hc
  rw [hex n hn', exactPoly, roots_prod_X_sub_C] at hroot
  have hperiod : period (a : ℂ) = n := (mem_exactRoots hn' _).mp hroot
  obtain ⟨q, hq⟩ := orbit_dvd hG hn'
  have horbit : (Polynomial.map (algebraMap ℤ ℂ) (criticalOrbit n)).eval (a : ℂ) = 0 := by
    rw [hq, Polynomial.map_mul, eval_mul, hc, zero_mul]
  have ha := norm_le_two_of_orbit_root hn' horbit
  rw [Complex.norm_intCast] at ha
  have ha' : |a| ≤ 2 := by exact_mod_cast ha
  have hl := abs_le.mp ha'
  have hint : (fun z : ℤ => z^2+a)^[n] 0 = 0 := by
    change (Polynomial.map (algebraMap ℤ ℂ) (criticalOrbit n)).eval ((algebraMap ℤ ℂ) a) = 0 at horbit
    rw [eval_map_apply, ← map_zero (algebraMap ℤ ℂ)] at horbit
    have hzero := (show Function.Injective (algebraMap ℤ ℂ) from Int.cast_injective) horbit
    rw [← eval_iteration (RingHom.id ℤ) a n, Polynomial.map_id]
    exact hzero

  by_cases hpos : 0 < a
  · have hh (k : ℕ) : 0 < (fun z : ℤ => z^2+a)^[k+1] 0 := by
      rw [Function.iterate_succ_apply']
      positivity
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn'.ne'
    exact (hh k).ne' hint
  obtain ⟨hlo, hhi⟩ := hl
  interval_cases a
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = k + 2 := ⟨n-2, by omega⟩
    have hh (j : ℕ) : (fun z : ℤ => z^2 + (-2))^[j+2] 0 = 2 := by
      induction j with
      | zero => norm_num [Function.iterate_succ_apply']
      | succ j ih =>
        rw [show j+1+2 = (j+2)+1 by omega, Function.iterate_succ_apply', ih]
        norm_num
    have := hh k
    omega
  · have hh : IsPeriodicPt (fun z : ℂ => z^2+((-1 : ℤ) : ℂ)) 2 0 := by
      norm_num [IsPeriodicPt, IsFixedPt, Function.iterate_succ_apply']
    have hv := hh.minimalPeriod_dvd
    change period ((-1 : ℤ) : ℂ) ∣ 2 at hv
    rw [hperiod] at hv
    have := Nat.le_of_dvd (by decide : 0 < 2) hv
    omega
  · have hh : IsPeriodicPt (fun z : ℂ => z^2+((0 : ℤ) : ℂ)) 1 0 := by
      norm_num [IsPeriodicPt, IsFixedPt, Function.iterate_succ_apply']
    have hv := hh.minimalPeriod_dvd
    change period ((0 : ℤ) : ℂ) ∣ 1 at hv
    rw [hperiod] at hv
    have := Nat.le_of_dvd (by decide : 0 < 1) hv
    omega

private theorem gleason_degree_lower {G : ℕ → ℤ[X]} (hG : IsGleasonSequence G)
    {n : ℕ} (hn : 3 ≤ n) : 2 ^ (n-2) ≤ (G n).natDegree := by
  have hn' : 0 < n := by omega
  let s := n.divisors.erase n
  have hdvd (d : ℕ) (hd : d ∈ n.divisors) : d ∣ n := Nat.dvd_of_mem_divisors hd
  have hpos (d : ℕ) (hd : d ∈ n.divisors) : 0 < d := Nat.pos_of_dvd_of_pos (hdvd d hd) hn'
  have hdeg := congrArg natDegree (hG.2 n hn').2
  rw [natDegree_prod_of_monic _ _ (fun d hd => (hG.2 d (hpos d hd)).1), orbit_deg hn',
    ← Finset.sum_erase_add _ _ (Nat.mem_divisors.mpr ⟨dvd_rfl, hn'.ne'⟩)] at hdeg
  change (∑ d ∈ s, (G d).natDegree) + (G n).natDegree = _ at hdeg
  have hsubset : s ⊆ Finset.Ico 1 (n-1) := by
    intro d hd
    have hh := Finset.mem_erase.mp hd
    have hdpos := hpos d hh.2
    obtain ⟨k, hk⟩ := hdvd d hh.2
    have hk2 : 2 ≤ k := by
      by_contra! h
      interval_cases k <;> simp_all
    have hle : d * 2 ≤ n := hk ▸ Nat.mul_le_mul_left d hk2
    exact Finset.mem_Ico.mpr ⟨hdpos, by omega⟩
  have hsum : (∑ d ∈ s, (G d).natDegree) ≤ 2 ^ (n-2) - 1 := by
    calc
      _ ≤ ∑ d ∈ s, 2 ^ (d-1) := Finset.sum_le_sum fun d hd =>
        gleason_degree_le hG (hpos d (Finset.mem_of_mem_erase hd))
      _ ≤ ∑ d ∈ Finset.Ico 1 (n-1), 2 ^ (d-1) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsubset (fun _ _ _ => Nat.zero_le _)
      _ = _ := by
        rw [Finset.sum_Ico_eq_sum_range]
        simp only [Nat.add_sub_cancel_left, show n-1-1 = n-2 by omega]
        have hh (m : ℕ) : (∑ i ∈ Finset.range m, (2 : ℕ)^i) + 1 = 2^m := by
          induction m with
          | zero => simp
          | succ m ih => rw [Finset.sum_range_succ, pow_succ]; omega
        have := hh (n-2)
        omega
  rw [show n-1 = (n-2)+1 by omega, pow_succ] at hdeg
  omega


private theorem gleason_log_lower {G : ℕ → ℤ[X]} (hG : IsGleasonSequence G)
    (hex : ∀ n : ℕ, 0 < n → Polynomial.map (algebraMap ℤ ℂ) (G n) = exactPoly n)
    {n : ℕ} (hn : 3 ≤ n) : (Real.log (3 / 2) / 4) * (2 : ℝ)^n ≤ logDiscriminant (G n) := by
  have hn' : 0 < n := by omega
  have hm := (hG.2 n hn').1
  have ha := abs_discr_lower_of_no_integer_root (G n) hm (gleason_separable hG hn')
    (no_integer_root hG hex hn)
  have hb := Real.log_le_log (by positivity : 0 < (3 / 2 : ℝ) ^ (G n).natDegree) ha
  rw [Real.log_pow] at hb
  refine le_trans ?_ hb
  have hd : (2 : ℝ) ^ (n-2) ≤ ((G n).natDegree : ℝ) := by
    exact_mod_cast gleason_degree_lower hG hn
  have hpow : (2 : ℝ)^n = (2 : ℝ) ^ (n-2) * 4 := by
    nth_rw 1 [show n = n-2+2 by omega]
    rw [pow_add]
    norm_num
  have hlog : 0 ≤ Real.log (3 / 2 : ℝ) := Real.log_nonneg (by norm_num)
  rw [hpow]
  linarith [mul_le_mul_of_nonneg_right hd hlog]

/- All divisor terms are nonnegative, so the term at the full period suffices for divergence. -/
private theorem averaged_tendsto {G : ℕ → ℤ[X]} (hG : IsGleasonSequence G)
    {lower : ℝ} (hl : 0 < lower)
    (hbound : ∀ n : ℕ, 3 ≤ n → lower * (2 : ℝ)^n ≤ logDiscriminant (G n)) :
    Tendsto (fun n : ℕ => averagedLogDiscriminant G n / Real.log (n : ℝ)) atTop atTop := by
  have hsmall : Tendsto (fun n : ℕ => (n : ℝ)^2 / (2 : ℝ)^n) atTop (𝓝 0) :=
    tendsto_pow_const_div_const_pow_of_one_lt 2 (r := 2) (by norm_num)
  have hsmall' : Tendsto (fun n : ℕ => (n : ℝ)^2 / (2 : ℝ)^n) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨hsmall, ?_⟩
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    change 0 < (n : ℝ)^2 / (2 : ℝ)^n
    positivity
  have hlarge := hsmall'.inv_tendsto_nhdsGT_zero
  have hlarge' : Tendsto (fun n : ℕ => lower * ((2 : ℝ)^n / (n : ℝ)^2)) atTop atTop := by
    apply Filter.Tendsto.const_mul_atTop hl
    change Tendsto (fun n : ℕ => ((n : ℝ)^2 / (2 : ℝ)^n)⁻¹) atTop atTop at hlarge
    simpa only [inv_div] using hlarge
  refine tendsto_atTop_mono' atTop ?_ hlarge'
  filter_upwards [eventually_ge_atTop (3 : ℕ)] with n hn
  have hn' : 0 < n := by omega
  have hcast : 1 < (n : ℝ) := by exact_mod_cast (show 1 < n by omega)
  have hlog := Real.log_pos hcast
  have hnonneg (d : ℕ) (hd : d ∈ n.divisors) : 0 ≤ logDiscriminant (G d) := by
    have hpos := Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors hd) hn'
    have hD := discr_ne_zero_of_separable (hG.2 d hpos).1 (gleason_separable hG hpos)
    apply Real.log_nonneg
    exact_mod_cast Int.one_le_abs hD
  have hsum : lower * (2 : ℝ)^n ≤ ∑ d ∈ n.divisors, logDiscriminant (G d) :=
    (hbound n hn).trans (Finset.single_le_sum hnonneg (Nat.mem_divisors.mpr ⟨dvd_rfl, hn'.ne'⟩))
  have hden : (n : ℝ) * Real.log (n : ℝ) ≤ (n : ℝ)^2 := by
    rw [pow_two]
    have := Real.log_le_sub_one_of_pos (lt_trans zero_lt_one hcast)
    gcongr
    linarith
  rw [averagedLogDiscriminant, div_div, ← mul_div_assoc]
  exact (div_le_div_of_nonneg_left (by positivity) (by positivity) hden).trans
    (div_le_div_of_nonneg_right hsum (by positivity))

end GleasonProof

theorem OMA.solution : type_of% @OMA.S_mo_362215.main := by
  obtain ⟨G, hG, hex⟩ := GleasonProof.exists_gleason
  have hl : 0 < Real.log (3 / 2 : ℝ) / 4 := div_pos (Real.log_pos (by norm_num)) (by norm_num)
  exact ⟨G, hG,
    fun n hn => GleasonProof.discr_ne_zero_of_separable (hG.2 n hn).1 (GleasonProof.gleason_separable hG hn),
    ⟨_, Real.log 4, hl, Real.log_pos (by norm_num), fun n hn =>
      ⟨GleasonProof.gleason_log_lower hG hex hn, GleasonProof.gleason_log_upper hG (by omega)⟩⟩,
    GleasonProof.averaged_tendsto hG hl (fun _ hn => GleasonProof.gleason_log_lower hG hex hn)⟩
