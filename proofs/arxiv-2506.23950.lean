import OMAStatements.S_arxiv_2506_23950

open scoped BigOperators
open MvPolynomial

open UniqueFactorizationMonoid OMA.S_arxiv_2506_23950

variable {k : ℕ}

private theorem primitive {a b : ℕ} {g : Fin a → Fin b → R k} {r : Fin a → R k}
    (hr : r ≠ 0) (hrel : oneRelation g r) {p : R k} (hp : Prime p) :
    ∃ i, ¬ p ∣ r i := by
  classical
  by_contra! h
  choose c hc using h
  have hr0 := (hrel r).2 ⟨1, by simp⟩
  have hh : p • combo g c = 0 := by
    funext t
    have ht := congrFun hr0 t
    simp only [combo, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at ht ⊢
    simpa only [hc, Finset.mul_sum, mul_assoc] using ht
  have hc0 : combo g c = 0 := by
    funext t
    have ht := congrFun hh t
    exact (mul_eq_zero.mp ht).resolve_left hp.ne_zero
  obtain ⟨s, hs⟩ := (hrel c).mp hc0
  obtain ⟨j, hj⟩ : ∃ j, r j ≠ 0 := by
    by_contra! H
    exact hr (funext H)
  have hj' : r j = (p * s) * r j := by
    calc
      r j = p * c j := hc j
      _ = (p * s) * r j := by rw [show c j = s * r j from congrFun hs j, mul_assoc]
  apply hp.not_isUnit
  exact isUnit_iff_dvd_one.mpr ⟨s, (mul_right_cancel₀ hj (by simpa using hj'.symm)).symm⟩

private theorem perturb {a : ℕ} (hk : 2 ≤ k) (d : Fin a → ℕ)
    (r : Fin a → R k) (i j : Fin a) (hd : ∀ t, d i ≤ d t) (hj : r j ≠ 0)
    (hprim : ∀ p : R k, Prime p → ∃ t, ¬ p ∣ r t) :
    ∃ u : Fin a → R k, u i = 0 ∧ (∀ t, (u t).IsHomogeneous (d t - d i)) ∧
      IsRelPrime (r j) (r i + ∑ t, u t * r t) := by
  classical
  let z : Fin k := ⟨0, by omega⟩
  let o : Fin k := ⟨1, by omega⟩
  have hzo : z ≠ o := by intro h; exact (by decide : (0 : ℕ) ≠ 1) (congrArg Fin.val h)
  let q (t : Fin a) (l : Bool) : R k := if t = i then
      (if l then 0 else r i)
    else (X (if l then o else z)) ^ (d t - d i) * r t
  let L (c : Fin a × Bool → ℂ) : R k := ∑ x, C (c x) * q x.1 x.2
  let _ : StrongNormalizationMonoid (R k) := UniqueFactorizationMonoid.strongNormalizationMonoid
  let factors := (normalizedFactors (r j)).toFinset
  let bad (p : R k) : Subspace ℂ (Fin a × Bool → ℂ) :=
    { carrier := {c | p ∣ L c}
      zero_mem' := by simp [L]
      add_mem' := by
        intro x y hx hy
        change p ∣ L x at hx
        change p ∣ L y at hy
        change p ∣ L (x + y)
        simpa only [L, Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib] using dvd_add hx hy
      smul_mem' := by
        intro c x hx
        change p ∣ L x at hx
        change p ∣ L (c • x)
        simpa only [L, Pi.smul_apply, smul_eq_mul, map_mul, mul_assoc, ← Finset.mul_sum]
          using dvd_mul_of_dvd_right hx (C c) }
  let noBase : Subspace ℂ (Fin a × Bool → ℂ) :=
    LinearMap.ker (LinearMap.proj (i, false))
  have hbad (p : R k) (hp : p ∈ factors) : bad p ≠ ⊤ := by
    have hp' : Prime p := prime_of_normalized_factor p (Multiset.mem_toFinset.mp hp)
    obtain ⟨t, ht⟩ := hprim p hp'
    have hx : ¬ (p ∣ (X z : R k)) ∨ ¬ p ∣ (X o : R k) := by
      by_contra! h
      have h1 : Associated p (X z : R k) :=
        hp'.associated_of_dvd (show Prime (X z : R k) from X_prime) h.1
      exact hzo (X_dvd_X.mp (h1.dvd_iff_dvd_left.mp h.2))
    have hw l (he : t ≠ i) (hl : ¬ p ∣ (X (if l then o else z) : R k)) :
        ¬ p ∣ q t l := by
      simp only [q, he, if_false, hp'.dvd_mul, not_or]
      exact ⟨fun hpw => hl (hp'.dvd_of_dvd_pow hpw), ht⟩
    obtain ⟨l, hl⟩ : ∃ l, ¬ p ∣ q t l := by
      by_cases he : t = i
      · exact ⟨false, by simpa [q, he] using ht⟩
      · rcases hx with hx | hx
        · exact ⟨false, hw false he (by simpa using hx)⟩
        · exact ⟨true, hw true he (by simpa using hx)⟩
    intro htop
    have hm : (fun x => if x = (t,l) then 1 else 0) ∈ bad p := by simp [htop]
    exact hl (by simpa [bad, L, apply_ite] using hm)
  have hnob : noBase ≠ ⊤ := by
    intro hh
    have h : (fun _ => 1) ∈ noBase := by rw [hh]; exact Submodule.mem_top
    simpa [noBase] using h
  let spaces := insert noBase (factors.image bad)
  have hnot : ⊤ ∉ spaces := by
    simp only [spaces, Finset.mem_insert, Finset.mem_image, not_or]
    exact ⟨Ne.symm hnob, by rintro ⟨p, hp, htop⟩; exact hbad p hp htop⟩
  obtain ⟨c, hc⟩ : ∃ c, c ∉ ⋃ S ∈ spaces, (S : Set (Fin a × Bool → ℂ)) := by
    by_contra! h
    exact (Subspace.biUnion_ne_univ_of_top_notMem hnot) (Set.eq_univ_of_forall h)
  have hcS (S : Subspace ℂ (Fin a × Bool → ℂ)) (hS : S ∈ spaces) : c ∉ S :=
    fun hc' => hc (Set.mem_iUnion₂.mpr ⟨S, hS, hc'⟩)
  have hci : c (i,false) ≠ 0 := by
    intro h
    apply hcS noBase (Finset.mem_insert_self _ _)
    simpa [noBase] using h
  let w := c (i,false)
  let u (t : Fin a) : R k := if t = i then 0 else
    C ((c (t,false)) / w) * (X z) ^ (d t - d i) +
    C ((c (t,true)) / w) * (X o) ^ (d t - d i)
  refine ⟨u, by simp [u], ?_, ?_⟩
  · intro t
    by_cases he : t = i
    · simp [u, he, isHomogeneous_zero]
    · simp only [u, he, if_false]
      exact (isHomogeneous_C_mul_X_pow _ _ _).add (isHomogeneous_C_mul_X_pow _ _ _)
  have hscale (x : ℂ) : (C w : R k) * C (x / w) = C x := by
    rw [← map_mul, mul_div_cancel₀ _ hci]
  have hL : L c = C w * (r i + ∑ t, u t * r t) := by
    change (∑ x : Fin a × Bool, C (c x) * q x.1 x.2) = _
    rw [Fintype.sum_prod_type, mul_add, Finset.mul_sum]
    calc
      (∑ t, ∑ l : Bool, C (c (t,l)) * q t l) =
          ∑ t, ((if t = i then C w * r i else 0) + C w * (u t * r t)) := by
        apply Finset.sum_congr rfl
        intro t _
        rw [Fintype.sum_bool]
        by_cases he : t = i
        · subst t
          simp [q, u, w, add_comm]
        · simp only [q, u, he, Bool.false_eq_true,
            ↓reduceIte, add_mul, mul_add, ← mul_assoc, hscale, zero_add]
          ac_rfl
      _ = C w * r i + ∑ t, C w * (u t * r t) := by
        rw [Finset.sum_add_distrib]
        simp
  apply (isRelPrime_iff_no_prime_factors hj).mpr
  intro p hp hpu hprime
  obtain ⟨q', hq', hAssoc⟩ := exists_mem_normalizedFactors_of_dvd hj hprime.irreducible hp
  have hqd : q' ∣ r i + ∑ t, u t * r t := hAssoc.dvd_iff_dvd_left.mp hpu
  have hmem : q' ∈ factors := Multiset.mem_toFinset.mpr hq'
  have hS : bad q' ∈ spaces := Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hmem)
  apply hcS _ hS
  change q' ∣ L c
  rw [hL]
  exact dvd_mul_of_dvd_right hqd (C w)

set_option maxHeartbeats 260000 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2506_23950.main := by
  intro k hk f _hfhom _hred g d r e hg _hpos hm hf hr hrel _hd _linear
  classical
  have hr0 := (hrel r).2 ⟨1, by simp⟩
  have hrcoeff := hm r hr0
  have hne : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  obtain ⟨i, _, hi⟩ := Finset.exists_min_image Finset.univ d hne
  have hmin t : d i ≤ d t := hi t (Finset.mem_univ t)
  have hprim p (hp : Prime p) := primitive hr hrel hp
  obtain ⟨j, hij, hj⟩ : ∃ j, i ≠ j ∧ r j ≠ 0 := by
    by_contra! h
    have hnz : r i ≠ 0 := by
      intro hi0
      apply hr
      funext t
      by_cases ht : i = t
      · simpa [← ht] using hi0
      · exact h t ht
    have hnu : ¬ IsUnit (r i) := by
      intro hu
      exact (hu.map constantCoeff).ne_zero (hrcoeff i)
    obtain ⟨p,hp,hpi⟩ := WfDvdMonoid.exists_irreducible_factor hnu hnz
    obtain ⟨t,ht⟩ := hprim p hp.prime
    by_cases he : i = t
    · exact ht (he ▸ hpi)
    · exact ht (h t he ▸ dvd_zero p)
  obtain ⟨u, hui, hu, hcop⟩ := perturb hk d r i j hmin hj hprim
  let U (c : Fin k → R k) := ∑ l, c l * u l
  let A (c : Fin k → R k) (t : Fin k) := c t - if t = i then U c else 0
  let B (c : Fin k → R k) (t : Fin k) := c t + if t = i then U c else 0
  have UA (c) : U (A c) = U c := by
    apply Finset.sum_congr rfl
    intro l _
    by_cases hl : l = i <;> simp [A, hl, hui]
  have UB (c) : U (B c) = U c := by
    apply Finset.sum_congr rfl
    intro l _
    by_cases hl : l = i <;> simp [B, hl, hui]
  have AB (c) : A (B c) = c := by funext t; simp [A, B, UB]
  have BA (c) : B (A c) = c := by funext t; simp [A, B, UA]
  let rr := B r
  let gg (l : Fin k) (t : Fin k) := g l t - u l * g i t
  have hc (c) : combo gg c = combo g (A c) := by
    funext t
    simp only [combo, gg, A, mul_sub, sub_mul, Finset.sum_sub_distrib, ← mul_assoc]
    congr 1
    simp [U, ite_mul, Finset.sum_mul]
  have hrr (s : R k) : B (fun t => s * r t) = fun t => s * rr t := by
    have hU : U (fun t => s * r t) = s * U r := by
      simp [U, Finset.mul_sum, mul_assoc]
    funext t
    by_cases ht : t = i <;> simp [rr, B, hU, ht, mul_add]
  have hggrel : oneRelation gg rr := by
    intro c
    rw [hc, hrel]
    constructor
    · rintro ⟨s, hs⟩
      exact ⟨s, by rw [← BA c, hs, hrr]⟩
    · rintro ⟨s, rfl⟩
      exact ⟨s, by rw [← hrr, AB]⟩
  have hri : rr i = r i + U r := by simp [rr, B]
  have hrj : rr j = r j := by simp [rr, B, Ne.symm hij]
  have hcprime : IsRelPrime (rr j) (rr i) := by
    simpa [hri, hrj, U, mul_comm] using hcop
  have hrj0 : rr j ≠ 0 := hrj ▸ hj
  refine ⟨gg, ?_, ?_, ?_, i, j, hij, ?_⟩
  · intro l t
    apply (hg l t).sub
    have hdegree : d l - d i + d i = d l := Nat.sub_add_cancel (hmin l)
    simpa only [hdegree] using (hu l).mul (hg i t)
  · intro c hzero l
    obtain ⟨s, rfl⟩ := (hggrel c).mp hzero
    simp only [map_mul, rr, B, map_add, U, map_sum, hrcoeff, zero_mul,
      Finset.sum_const_zero, mul_zero, apply_ite, ite_self, add_zero]
  · intro v
    rw [hf]
    constructor
    · rintro ⟨c, rfl⟩
      exact ⟨B c, by rw [hc, AB]⟩
    · rintro ⟨c, rfl⟩
      exact ⟨A c, (hc c).symm⟩
  constructor
  · intro c hsup hzero
    obtain ⟨s, rfl⟩ := (hggrel c).mp hzero
    have hs : s = 0 := (mul_eq_zero.mp hsup.2).resolve_right hrj0
    funext t
    simp [hs]
  · intro c w hw
    rintro ⟨v, hv, he⟩
    let z (t : Fin k) := w * c t - v t
    have hz : combo gg z = 0 := by
      funext t
      have ht := congrFun he t
      simpa only [combo, z, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, sub_mul,
        Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum] using sub_eq_zero.mpr ht.symm
    obtain ⟨s, hs⟩ := (hggrel z).mp hz
    have hwi : w * c i = s * rr i := by simpa [z, hv.1] using congrFun hs i
    have hwj : w * c j = s * rr j := by simpa [z, hv.2] using congrFun hs j
    have hcross : rr j * c i = rr i * c j := by
      apply mul_left_cancel₀ hw
      calc
        w * (rr j * c i) = rr j * (w * c i) := by ring
        _ = rr i * (w * c j) := by rw [hwi, hwj]; ring
        _ = w * (rr i * c j) := by ring
    have hdvd : rr j ∣ rr i * c j := ⟨c i, hcross.symm⟩
    have hdiv : rr j ∣ c j := IsRelPrime.dvd_of_dvd_mul_left hcprime hdvd
    obtain ⟨b, hb⟩ := hdiv
    have hbi : c i = b * rr i := by
      apply mul_left_cancel₀ hrj0
      calc
        rr j * c i = rr i * c j := hcross
        _ = rr i * (rr j * b) := congrArg (rr i * ·) hb
        _ = rr j * (b * rr i) := by ac_rfl
    let c' (t : Fin k) := c t - b * rr t
    have hbj : c j = b * rr j := hb.trans (mul_comm _ _)
    refine ⟨c', ⟨sub_eq_zero.mpr hbi, sub_eq_zero.mpr hbj⟩, ?_⟩
    have hb0 := (hggrel (fun t => b * rr t)).mpr ⟨b, rfl⟩
    funext t
    have ht := congrFun hb0 t
    simp only [combo, Pi.zero_apply] at ht
    simp only [combo, c', sub_mul, Finset.sum_sub_distrib, ht, sub_zero]


