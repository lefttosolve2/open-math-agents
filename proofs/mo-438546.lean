import OMAStatements.S_mo_438546

open OMA.S_mo_438546

private theorem first_return_factorization {ι A : Type*} [Monoid A] (M : ι → A)
    (w : List ι) (hw : (w.map M).prod = 1) :
    ∃! ws : List (List ι), ws.flatten = w ∧
      ∀ u ∈ ws, u ≠ [] ∧ (u.map M).prod = 1 ∧
        ∀ a b : List ι, u = a ++ b → a ≠ [] → b ≠ [] → (a.map M).prod ≠ 1 := by
  classical
  let P := fun u : List ι => u ≠ [] ∧ (u.map M).prod = 1 ∧
      ∀ a b : List ι, u = a ++ b → a ≠ [] → b ≠ [] → (a.map M).prod ≠ 1
  change ∃! ws : List (List ι), ws.flatten = w ∧ ∀ u ∈ ws, P u
  induction w using (measure List.length).wf.induction with
  | h w ih =>
    by_cases he : w = []
    · subst w
      refine ⟨[], by simp, ?_⟩
      intro ws ⟨hflat, hP⟩
      cases ws with
      | nil => rfl
      | cons x xs =>
        simp only [List.flatten_cons, List.append_eq_nil_iff] at hflat
        exact ((hP x (by simp)).1 hflat.1).elim
    let good := fun n : ℕ => 0 < n ∧ n ≤ w.length ∧ ((w.take n).map M).prod = 1
    have hgood : ∃ n, good n := ⟨w.length, List.length_pos_iff.mpr he, le_rfl, by simpa using hw⟩
    let n := Nat.find hgood
    obtain ⟨hn, hnle, hprod⟩ := Nat.find_spec hgood
    let u := w.take n
    let v := w.drop n
    have hlen : u.length = n := by rw [List.length_take]; exact Nat.min_eq_left hnle
    have huv : u ++ v = w := List.take_append_drop _ _
    have hni (k : ℕ) (hkn : k < n) : ¬ good k := Nat.find_min hgood hkn
    have hvprod : (v.map M).prod = 1 := by
      rw [← huv, List.map_append, List.prod_append, hprod, one_mul] at hw
      exact hw
    have hu : P u := by
      refine ⟨fun h => by simp [h] at hlen; omega, hprod, ?_⟩
      intro a b hab ha hb hpa
      have halt : a.length < n := by
        have h := List.length_pos_iff.mpr hb
        rw [hab, List.length_append] at hlen
        omega
      have htake : w.take a.length = a := by rw [← huv, hab, List.append_assoc]; simp
      exact hni _ halt ⟨List.length_pos_iff.mpr ha, halt.le.trans hnle, by simpa [htake] using hpa⟩
    have hvlt : v.length < w.length := by
      have h := congrArg List.length huv
      simp only [List.length_append, hlen] at h
      omega
    obtain ⟨ws, ⟨hws, hpws⟩, huniq⟩ := ih v hvlt hvprod
    refine ⟨u :: ws, ⟨by simpa [hws] using huv, by simpa using And.intro hu hpws⟩, ?_⟩
    intro zs ⟨hzflat, hzs⟩
    cases zs with
    | nil => exact (he hzflat.symm).elim
    | cons z zs =>
      have hzw : z ++ zs.flatten = w := hzflat
      have hPz := hzs z (by simp)
      have hztake : w.take z.length = z := by rw [← hzw]; simp
      have hzlen : z.length ≤ w.length := by
        have h := congrArg List.length hzw
        simp only [List.length_append] at h
        omega
      have hnz : n ≤ z.length :=
        Nat.find_min' hgood ⟨List.length_pos_iff.mpr hPz.1, hzlen, by simpa [hztake] using hPz.2.1⟩
      have hzEq : z = u := by
        have htake : z.take n = u := by rw [← hztake, List.take_take, Nat.min_eq_left hnz]
        have e : u ++ z.drop n = z := by rw [← htake, List.take_append_drop]
        by_contra hne
        exact hPz.2.2 u (z.drop n) e.symm hu.1 (by
          intro h
          exact hne (by simpa [h] using e.symm)) hu.2.1
      subst z
      congr
      apply huniq
      exact ⟨List.append_cancel_left (hzw.trans huv.symm), fun a ha => hzs a (by simp [ha])⟩

theorem OMA.solution : type_of% @OMA.S_mo_438546.main := by
  constructor
  · intro ι d M w hw
    exact first_return_factorization M w hw
  · classical
    let a : Bool → ℂ := fun b => if b then 2 else (2 : ℂ)⁻¹
    let M : Bool → Matrix (Fin 1) (Fin 1) ℂ := fun b => Matrix.scalar _ (a b)
    refine ⟨M, ?_⟩
    have hprod (w : List Bool) : FreeMonoid.lift M (FreeMonoid.ofList w) =
        Matrix.scalar _ ((w.map a).prod) := by
      rw [FreeMonoid.lift_apply]
      change (w.map M).prod = _
      induction w with
      | nil => exact (map_one (Matrix.scalar (Fin 1))).symm
      | cons h t ih =>
        simp only [List.map_cons, List.prod_cons, ih]
        exact (map_mul (Matrix.scalar (Fin 1)) (a h) ((t.map a).prod)).symm
    have hm (w : List Bool) : FreeMonoid.ofList w ∈ identityWords M ↔ (w.map a).prod = 1 := by
      rw [identityWords, MonoidHom.mem_mker]
      rw [hprod, ← map_one (Matrix.scalar (Fin 1))]
      constructor
      · intro e
        have h := congrArg (fun q : Matrix (Fin 1) (Fin 1) ℂ => q 0 0) e
        simpa [Matrix.scalar_apply] using h
      · intro h; rw [h]
    have hrep (k l : ℕ) :
        ((List.replicate k true ++ List.replicate l false).map a).prod = 1 ↔ k = l := by
      simp only [List.map_append, List.prod_append, List.map_replicate, List.prod_replicate, a,
        if_true, Bool.false_eq_true, if_false, inv_pow]
      rw [← div_eq_mul_inv, div_eq_one_iff_eq (pow_ne_zero _ (by norm_num))]
      constructor
      · intro h
        have h' : (2 : ℝ) ^ k = 2 ^ l := by exact_mod_cast h
        exact (pow_right_injective₀ (by norm_num : 0 < (2 : ℝ)) (by norm_num)) h'
      · rintro rfl
        rfl
    rintro ⟨s, hs⟩
    let n := s.sup (fun w : FreeMonoid Bool => (FreeMonoid.toList w).length) + 1
    let w : List Bool := List.replicate n true ++ List.replicate n false
    have hmem : FreeMonoid.ofList w ∈ Submonoid.closure (↑s : Set (FreeMonoid Bool)) := by
      rw [hs]
      exact (hm w).mpr ((hrep n n).mpr rfl)
    have hnonempty : w ≠ [] := by simp [w, n]
    obtain ⟨ws, hws, hmul⟩ := Submonoid.exists_list_of_mem_closure hmem
    have hflat := congrArg FreeMonoid.toList hmul
    rw [FreeMonoid.toList_prod] at hflat
    let ls := ws.map FreeMonoid.toList
    have hls : ls.flatten = w := hflat
    have hlsS (u : List Bool) (hu : u ∈ ls) : FreeMonoid.ofList u ∈ s := by
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hu
      simpa using hws v hv
    have hpref : ∀ u : List Bool, u ≠ [] → (∃ v, u ++ v = w) →
        (u.map a).prod = 1 → u = w := by
      rintro u hu ⟨v, hv⟩ hua
      have he : w.take u.length = u := by rw [← hv]; simp
      have hle : u.length ≤ 2 * n := by
        have e := congrArg List.length hv
        simp [w] at e
        omega
      by_cases hut : u.length ≤ n
      · have e : u = List.replicate u.length true := by
          rw [← he]
          simp [w, List.take_append_of_le_length, hut]
        have hnum := (hrep u.length 0).mp (by simpa [← e] using hua)
        exact False.elim (hu (List.length_eq_zero_iff.mp hnum))
      · have e : u = List.replicate n true ++ List.replicate (u.length - n) false := by
          rw [← he]
          simp [w, List.take_append, List.take_replicate, Nat.min_eq_right (by omega : n ≤ u.length),
            Nat.min_eq_left (by omega : u.length - n ≤ n)]
        have hnum := (hrep n (u.length - n)).mp (by rwa [← e])
        have hlen : u.length = w.length := by simp [w]; omega
        rw [← he, hlen, List.take_length]
    have ex : ∃ u ∈ ls, u ≠ [] ∧ ∃ v, u ++ v = w := by
      clear hmul hflat hws hlsS
      generalize he : ls = zs at hls ⊢
      clear he ws ls
      induction zs with
      | nil => exact (hnonempty hls.symm).elim
      | cons z zs ih =>
        by_cases hz : z = []
        · subst z
          simp only [List.flatten_cons, List.nil_append] at hls
          obtain ⟨u, hu, h⟩ := ih hls
          exact ⟨u, by simp [hu], h⟩
        · exact ⟨z, by simp, hz, zs.flatten, hls⟩
    obtain ⟨u, hu, hne, hv⟩ := ex
    have huS : FreeMonoid.ofList u ∈ s := hlsS u hu
    have huh : FreeMonoid.ofList u ∈ identityWords M := by rw [← hs]; exact Submonoid.subset_closure huS
    have eu := hpref u hne hv ((hm u).mp huh)
    have hbound : u.length ≤ s.sup (fun w : FreeMonoid Bool => (FreeMonoid.toList w).length) :=
      Finset.le_sup (f := fun w : FreeMonoid Bool => (FreeMonoid.toList w).length)
        (b := FreeMonoid.ofList u) huS
    rw [eu, show w.length = n + n by simp [w]] at hbound
    dsimp [n] at hbound
    omega
