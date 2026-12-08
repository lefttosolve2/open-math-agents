import OMAStatements.S_mo_341854

open scoped BigOperators Matrix
open Module Submodule Finset MvPolynomial
namespace OMA.S_mo_341854

abbrev Edge (k : ℕ) := {p : Fin k × Fin k // p.1 < p.2}
abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℂ
abbrev Vec (n : ℕ) := Fin n → ℂ

lemma matrix_finrank (n : ℕ) : finrank ℂ (Mat n) = n ^ 2 := by
  simp [Module.finrank_matrix, pow_two]

lemma edge_card (k : ℕ) : Fintype.card (Edge k) = k.choose 2 := by
  classical
  simpa only [Edge, Finset.univ_product_univ, Finset.card_univ, Fintype.card_fin,
    Fintype.card_subtype] using
      (Finset.card_product_filter_lt (s := (Finset.univ : Finset (Fin k))))

lemma eq_arith {n k : ℕ} (h : n ^ 2 = 1 + k * (k + 1) / 2) :
    n ^ 2 = 1 + k + k.choose 2 ∧ 2 * (k.choose 2) = k * (k - 1) := by
  have ht := Nat.choose_two_right k
  have hdiv : 2 ∣ k * (k - 1) := by
    by_cases hk : k % 2 = 0
    · exact dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero hk) _
    · exact dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero (by omega)) _
  have ht' := Nat.mul_div_cancel' hdiv
  rw [← ht] at ht'
  have he : k * (k + 1) = 2 * k + k * (k - 1) := by
    cases k with
    | zero => simp
    | succ k => simp; ring
  rw [he, ← ht', ← Nat.mul_add, Nat.mul_div_cancel_left _ (by decide)] at h
  omega

lemma eq_bounds {n k : ℕ} (h : n ^ 2 = 1 + k + k.choose 2)
    (ht : 2 * k.choose 2 = k * (k - 1)) (hn : 2 ≤ n) : n ≤ k ∧ k + 2 ≤ n + n := by
  have hk : 1 ≤ k := by
    by_contra! hh
    interval_cases k
    simp at h
    nlinarith
  have he : k * (k - 1) + k = k * k := by
    calc
      _ = k*((k-1)+1) := by rw [Nat.mul_add, mul_one]
      _ = _ := by congr 1; omega
  constructor
  · by_contra! hlt
    have hh := Nat.mul_self_le_mul_self (show k+1 ≤ n by omega)
    nlinarith
  · by_contra! hlt
    have hh := Nat.mul_self_le_mul_self (show 2*n ≤ k+1 by omega)
    nlinarith

lemma top_rows {k n : ℕ} (hn : 0 < n) (hk : n ≤ k) (d : Fin k → ℕ) :
    ∃ S : Finset (Fin k), ∃ a ∈ S, S.card = n ∧
      (∀ i ∈ S, d a ≤ d i) ∧ ∀ i ∉ S, d i ≤ d a := by
  classical
  have hn' : n ≤ (univ : Finset (Fin k)).card := by simpa using hk
  obtain ⟨s, hsu, hsc⟩ := exists_subset_card_eq hn'
  obtain ⟨S, hS, hmax⟩ := exists_max_image (univ.powersetCard n : Finset (Finset (Fin k)))
    (fun t => ∑ i ∈ t, d i) ⟨s, mem_powersetCard.mpr ⟨hsu, hsc⟩⟩
  have hSc := (mem_powersetCard.mp hS).2
  obtain ⟨a, ha, hmin⟩ := exists_min_image S d (card_pos.mp (hSc ▸ hn))
  refine ⟨S, a, ha, hSc, hmin, ?_⟩
  intro i hi
  have hit : i ∉ S.erase a := fun h => hi (mem_of_mem_erase h)
  have hm := hmax (insert i (S.erase a)) (mem_powersetCard.mpr ⟨subset_univ _, by
    rw [card_insert_of_notMem hit, card_erase_of_mem ha, hSc]; omega⟩)
  rw [sum_insert hit] at hm
  have hs := sum_erase_add S d ha
  omega

lemma budget {n k e : ℕ} (hn : 2 ≤ n) (hk : n ≤ k) (hk' : k + 2 ≤ n+n)
    (hx : n^2 = 1+k+k.choose 2) (hy : 2*k.choose 2 = k*(k-1))
    (d : Fin k → ℕ) (hd : ∀ i, d i ≤ k-1) (hsum : ∑ i, d i = 2*e)
    (S : Finset (Fin k)) (a : Fin k) (hS : S.card = n)
    (hmin : ∀ i ∈ S, d a ≤ d i) (hmax : ∀ i ∉ S, d i ≤ d a) :
    k + e ≤ (∑ i ∈ S, min n (1+d i)) + (k-n-d a) := by
  classical
  let r := k-n
  let b := min (d a) (n-r-1)
  have hr : n+r=k := by dsimp [r]; omega
  have hr' : r+2 ≤ n := by omega
  have hc : Sᶜ.card = r := by simpa [r, hS] using card_compl S
  have hval : ∀ i ∈ S, d i + b ≤ 2 * min (n-1) (d i) := by
    intro i hi
    have h1 := hmin i hi
    have h2 := hd i
    dsimp [b]
    omega
  have ha := sum_le_sum hval
  rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, hS] at ha
  have hb : ∑ i ∈ Sᶜ, d i ≤ r * d a := by
    calc
      _ ≤ ∑ _i ∈ Sᶜ, d a := sum_le_sum fun i hi => hmax i (mem_compl.mp hi)
      _ = _ := by simp [hc]
  have hab := sum_add_sum_compl S d
  rw [hsum] at hab
  have hminsum : (∑ i ∈ S, min n (1+d i)) = n + ∑ i ∈ S, min (n-1) (d i) := by
    calc
      _ = ∑ i ∈ S, (1 + min (n-1) (d i)) := sum_congr rfl (fun i _ => by omega)
      _ = _ := by simp [sum_add_distrib, hS]
  rw [hminsum]
  change k + e ≤ n + (∑ i ∈ S, min (n-1) (d i)) + (r-d a)
  have ha' : (∑ i ∈ S, d i) + n*b ≤ 2*(∑ i ∈ S, min (n-1) (d i)) := ha
  clear ha
  have hsum2 : 2*e + n*b ≤ 2*(∑ i ∈ S, min (n-1) (d i)) + r*d a := by omega
  by_cases hb' : d a ≤ n-r-1
  · have hh : b = d a := min_eq_left hb'
    rw [hh] at hsum2
    have hm := Nat.mul_le_mul_right (d a) hr'
    simp only [Nat.add_mul] at hm
    omega
  · have hh : b = n-r-1 := min_eq_right (by omega)
    rw [hh] at hsum2
    have hm := Nat.mul_le_mul_left r (hd a)
    have hkn : k-1+1=k := by omega
    have hnr : n-r-1+r+1=n := by omega
    have hn2 : n^2 = 1+k+k.choose 2 := hx
    have hz : 2*r+2 + r*(k-1) = n*(n-r-1) := by
      zify at hr hkn hnr hy hn2 ⊢
      nlinarith only [hr, hkn, hnr, hy, hn2, congrArg (fun x : ℤ => x * (k : ℤ)) hr,
        congrArg (fun x : ℤ => x * (n : ℤ)) hnr, congrArg (fun x : ℤ => x * (k : ℤ)) hkn,
        congrArg (fun x : ℤ => x * (r : ℤ)) hkn, congrArg (fun x : ℤ => x * (r : ℤ)) hr,
        congrArg (fun x : ℤ => x * (n : ℤ)) hr]
    omega

abbrev directed {k : ℕ} (s : Finset (Edge k)) : Finset (Fin k × Fin k) :=
  s.map ⟨Subtype.val, Subtype.val_injective⟩ ∪
    s.map ⟨fun p => p.val.swap, Prod.swap_injective.comp Subtype.val_injective⟩

abbrev neighbors {k : ℕ} (s : Finset (Edge k)) (i : Fin k) : Finset (Fin k) :=
  univ.filter fun j => (i,j) ∈ directed s

lemma directed_mem {k : ℕ} {s : Finset (Edge k)} {i j : Fin k} :
    (i,j) ∈ directed s ↔ ∃ p ∈ s, (i,j) = p.val ∨ (i,j) = p.val.swap := by
  simp only [directed, mem_union, mem_map, Function.Embedding.coeFn_mk]
  constructor
  · rintro (⟨p, hp, h⟩ | ⟨p, hp, h⟩)
    · exact ⟨p, hp, Or.inl h.symm⟩
    · exact ⟨p, hp, Or.inr h.symm⟩
  · rintro ⟨p, hp, h | h⟩
    · exact Or.inl ⟨p, hp, h.symm⟩
    · exact Or.inr ⟨p, hp, h.symm⟩

lemma no_self {k : ℕ} (s : Finset (Edge k)) (i : Fin k) : i ∉ neighbors s i := by
  simp only [neighbors, mem_filter, mem_univ, true_and, directed_mem]
  rintro ⟨p, hp, h | h⟩
  · have he := Prod.ext_iff.mp h
    exact p.property.ne (he.1.symm.trans he.2)
  · have he := Prod.ext_iff.mp h
    exact p.property.ne (he.2.symm.trans he.1)

lemma degree_sum {k : ℕ} (s : Finset (Edge k)) :
    ∑ i, (neighbors s i).card = 2 * s.card := by
  classical
  have hc : (directed s).card = 2*s.card := by
    rw [directed, card_union_of_disjoint, card_map, card_map, two_mul]
    rw [disjoint_left]
    intro x h1 h2
    obtain ⟨p, _, rfl⟩ := mem_map.mp h1
    obtain ⟨q, _, hq⟩ := mem_map.mp h2
    have hp := p.property
    have hq' := q.property
    change q.val.swap = p.val at hq
    rw [← hq] at hp
    exact (not_lt_of_ge hq'.le) hp
  rw [← hc, (directed s).card_eq_sum_card_fiberwise (f := Prod.fst) (fun _ _ => mem_univ _)]
  apply sum_congr rfl
  intro i hi
  apply card_bij (fun j _ => (i,j))
  · intro j hj; simpa [neighbors] using hj
  · simp
  · rintro ⟨x,j⟩ hj
    obtain ⟨hj, rfl⟩ := mem_filter.mp hj
    exact ⟨j, by simpa [neighbors] using hj, rfl⟩

lemma row_choices {n k : ℕ} (hn : 2 ≤ n) (hk : n ≤ k) (hk' : k+2 ≤ n+n)
    (hx : n^2 = 1+k+k.choose 2) (hy : 2*k.choose 2 = k*(k-1)) (s : Finset (Edge k)) :
    ∃ S : Finset (Fin k), ∃ a ∈ S, S.card = n ∧ ∃ C : Fin k → Finset (Fin k),
      (∀ i ∈ S, (C i).card ≤ n ∧ C i ⊆
        insert i (neighbors s i) ∪ (if i = a then Sᶜ else ∅)) ∧
      k + s.card ≤ ∑ i ∈ S, (C i).card := by
  classical
  let d : Fin k → ℕ := fun i => (neighbors s i).card
  have hd (i : Fin k) : d i ≤ k-1 := by
    have hs : neighbors s i ⊆ univ.erase i := by
      intro j hj
      exact mem_erase.mpr ⟨fun h => no_self s i (h ▸ hj), mem_univ _⟩
    simpa [d] using card_le_card hs
  obtain ⟨S, a, ha, hS, hm, hM⟩ := top_rows (by omega) hk d
  let B := fun i => insert i (neighbors s i) ∪ (if i = a then Sᶜ else ∅)
  have hC (i : Fin k) : ∃ T ⊆ B i, T.card = min n (B i).card := exists_subset_card_eq (min_le_right ..)
  choose C hCB hCn using hC
  refine ⟨S, a, ha, hS, C, fun i hi => ⟨hCn i ▸ min_le_left .., hCB i⟩, ?_⟩
  have he (i : Fin k) : (insert i (neighbors s i)).card = 1+d i := by
    rw [card_insert_of_notMem (no_self s i), add_comm]
  have hcmp (i : Fin k) : min n (1+d i) ≤ (C i).card := by
    rw [hCn, ← he]
    exact min_le_min_left n (card_le_card subset_union_left)
  have hca : min n (1+d a) + (k-n-d a) ≤ (C a).card := by
    by_cases hlt : d a < k-n
    · rw [hCn]
      apply le_min
      · have := min_le_right n (1+d a)
        omega
      · have hsub : insert a Sᶜ ⊆ B a := by
          intro i hi
          simp only [B, mem_union, mem_insert] at hi ⊢
          tauto
        have h := card_le_card hsub
        rw [card_insert_of_notMem (by simpa using ha), card_compl, hS, Fintype.card_fin] at h
        have := min_le_right n (1+d a)
        omega
    · simpa [show k-n-d a = 0 by omega] using hcmp a
  have hh := sum_le_sum (s := S.erase a) (fun i _ => hcmp i)
  have hh1 := sum_erase_add S (fun i => min n (1+d i)) ha
  have hh2 := sum_erase_add S (fun i => (C i).card) ha
  have hb := budget hn hk hk' hx hy d hd (degree_sum s) S a hS hm hM
  omega

abbrev outer {R : Type*} [Mul R] {n : ℕ} (u v : Fin n → R) : Matrix (Fin n) (Fin n) R :=
  Matrix.of (fun i j => u i * v j)

abbrev allowed {k : ℕ} (s : Finset (Edge k)) (i j : Fin k) : Prop :=
  i = j ∨ ∃ p ∈ s, (i,j) = p.val ∨ (i,j) = p.val.swap

abbrev tensors {k n : ℕ} (u v : Fin k → Vec n) (s : Finset (Edge k)) : Set (Mat n) :=
  {A | ∃ i j, allowed s i j ∧ A = outer (u i) (v j)}

lemma full_spark {n k : ℕ} (C : Finset (Fin k)) (hC : C.card ≤ n) :
    LinearIndependent ℂ (fun j : ↥C => (fun l : Fin n => (j.val.val : ℂ) ^ l.val)) := by
  classical
  let m := C.card
  let e : Fin m ≃ ↥C := (Fintype.equivFinOfCardEq (Fintype.card_coe C)).symm
  let w : Fin m → ℂ := fun i => ((e i).val.val : ℂ)
  have hw : Function.Injective w := by
    intro i j h
    apply e.injective
    apply Subtype.ext
    apply Fin.ext
    exact Nat.cast_injective h
  have hli := Matrix.linearIndependent_rows_of_det_ne_zero (Matrix.det_vandermonde_ne_zero_iff.mpr hw)
  rw [Fintype.linearIndependent_iff]
  intro g hg j
  have hh : ∑ i : Fin m, g (e i) • (Matrix.vandermonde w).row i = 0 := by
    ext l
    have hh := congrFun hg (Fin.castLE hC l)
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply] at hh ⊢
    rw [← e.sum_comp (fun i : ↥C => g i • ((i.val.val : ℂ) ^ (Fin.castLE hC l).val))] at hh
    exact hh
  simpa using (Fintype.linearIndependent_iff.mp hli _ hh (e.symm j))

lemma special_rows {n k : ℕ} {s : Finset (Edge k)} (S : Finset (Fin k)) (a : Fin k)
    (ha : a ∈ S) (hS : S.card = n) (C : Fin k → Finset (Fin k))
    (hC : ∀ i ∈ S, (C i).card ≤ n ∧ ∀ j ∈ C i, allowed s i j ∨ (i = a ∧ j ∉ S)) :
    ∃ u : Fin k → Vec n, (∑ i ∈ S, (C i).card) ≤
      finrank ℂ (span ℂ (tensors u (fun j l => (j.val : ℂ)^l.val) s)) := by
  classical
  let v : Fin k → Vec n := fun j l => (j.val : ℂ)^l.val
  let e : ↥S ≃ Fin n := Fintype.equivFinOfCardEq (by simpa using hS)
  let u : Fin k → Vec n := fun i => Pi.single (if hi : i ∈ S then e ⟨i, hi⟩ else e ⟨a, ha⟩) 1
  let J := Σ i : ↥S, ↥(C i.val)
  let f : J → Mat n := fun p => outer (Pi.single (e p.1) 1) (v p.2.val)
  have hf : ∀ p : J, f p ∈ tensors u v s := by
    intro ⟨i,j⟩
    rcases (hC i i.property).2 j j.property with h | ⟨h1,h2⟩
    · exact ⟨i, j, h, by simp [f, u, i.property]⟩
    · have he : i = (⟨a, ha⟩ : ↥S) := Subtype.ext h1
      have heu : u j = Pi.single (e i) 1 := by simp [u, h2, he]
      exact ⟨j, j, Or.inl rfl, by change outer (Pi.single (e i) 1) (v j) = outer (u j) (v j); rw [heu]⟩
  have hfli : LinearIndependent ℂ f := by
    rw [Fintype.linearIndependent_iff]
    intro g hg ⟨i,j⟩
    have hrow : ∑ l : ↥(C i.val), g ⟨i,l⟩ • v l.val = 0 := by
      ext x
      have hh := congrFun (congrFun hg (e i)) x
      rw [Fintype.sum_sigma] at hh
      simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.zero_apply, f, Matrix.of_apply] at hh
      simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply]
      rw [← hh]
      symm
      rw [Finset.sum_eq_single i]
      · simp
      · intro a _ h
        have he : e a ≠ e i := fun eq => h (e.injective eq)
        simp [Pi.single_eq_of_ne (Ne.symm he)]
      · simp
    exact Fintype.linearIndependent_iff.mp (full_spark _ (hC i i.property).1) _ hrow j
  refine ⟨u, ?_⟩
  have hs : span ℂ (Set.range f) ≤ span ℂ (tensors u v s) :=
    span_mono (Set.range_subset_iff.mpr hf)
  have hle := Submodule.finrank_mono hs
  rw [finrank_span_eq_card hfli, Fintype.card_sigma] at hle
  simp only [Fintype.card_coe] at hle
  change (∑ i ∈ S.attach, (C i.val).card) ≤ finrank ℂ (span ℂ (tensors u v s)) at hle
  rw [Finset.sum_attach S (fun i => (C i).card)] at hle
  exact hle

lemma specialization {n k : ℕ} (hn : 2 ≤ n) (hk : n ≤ k) (hk' : k+2 ≤ n+n)
    (hx : n^2 = 1+k+k.choose 2) (hy : 2*k.choose 2 = k*(k-1)) (s : Finset (Edge k)) :
    ∃ u : Fin k → Vec n, k+s.card ≤ finrank ℂ (span ℂ (tensors u (fun j l => (j.val : ℂ)^l.val) s)) := by
  classical
  obtain ⟨S,a,ha,hS,C,hC,hb⟩ := row_choices hn hk hk' hx hy s
  obtain ⟨u, hu⟩ := special_rows S a ha hS C (s := s) (by
    intro i hi
    refine ⟨(hC i hi).1, ?_⟩
    intro j hj
    rcases mem_union.mp ((hC i hi).2 hj) with hh | hh
    · obtain rfl | he := mem_insert.mp hh
      · exact Or.inl (Or.inl rfl)
      · exact Or.inl (Or.inr (directed_mem.mp ((mem_filter.mp he).2)))
    · by_cases h : i = a
      · exact Or.inr ⟨h, mem_compl.mp (by simpa [h] using hh)⟩
      · simp [h] at hh)
  exact ⟨u, hb.trans hu⟩

universe v

lemma spanFinrank_map_mkQ {V : Type v} [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
    (P Q : Submodule ℂ V) :
    finrank ℂ (Q.map P.mkQ) + finrank ℂ P = finrank ℂ (Q ⊔ P : Submodule ℂ V) := by
  have h := LinearMap.finrank_range_add_finrank_ker (P.mkQ.comp Q.subtype)
  rw [LinearMap.range_comp, Submodule.range_subtype] at h
  have hker : LinearMap.ker (P.mkQ.comp Q.subtype) = P.comap Q.subtype := by
    rw [LinearMap.ker_comp, Submodule.ker_mkQ]
  rw [hker] at h
  let e : ↥(P.comap Q.subtype) ≃ₗ[ℂ] ↥(Q ⊓ P) :=
    { toFun := fun x => ⟨x.val.val, x.val.property, x.property⟩
      invFun := fun x => ⟨⟨x.val, x.property.1⟩, x.property.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  rw [e.finrank_eq] at h
  have h' := Submodule.finrank_sup_add_finrank_inf_eq Q P
  omega

abbrev familySpan {A V : Type*} [AddCommGroup V] [Module ℂ V]
    (F : A → Set V) (s : Finset A) : Submodule ℂ V := span ℂ (⋃ i ∈ (s : Set A), F i)

lemma familySpan_union {A V : Type*} [AddCommGroup V] [Module ℂ V] [DecidableEq A]
    (F : A → Set V) (s t : Finset A) : familySpan F (s ∪ t) = familySpan F s ⊔ familySpan F t := by
  unfold familySpan
  rw [show (⋃ i ∈ ((s ∪ t : Finset A) : Set A), F i) =
    (⋃ i ∈ (s : Set A), F i) ∪ (⋃ i ∈ (t : Set A), F i) by ext x; simp; aesop, span_union]

lemma familySpan_image {A V W : Type*} [AddCommGroup V] [AddCommGroup W]
    [Module ℂ V] [Module ℂ W] (F : A → Set V) (t : Finset A) (q : V →ₗ[ℂ] W) :
    familySpan (fun i => q '' F i) t = (familySpan F t).map q := by
  unfold familySpan
  rw [Submodule.map_span]
  congr 1
  ext x
  simp only [Set.mem_iUnion, Set.mem_image]
  constructor
  · rintro ⟨i, hi, y, hy, rfl⟩
    exact ⟨y, ⟨i, hi, hy⟩, rfl⟩
  · rintro ⟨y, ⟨i, hi, hy⟩, rfl⟩
    exact ⟨i, hi, y, hy, rfl⟩

lemma span_image_le_familySpan {A V : Type*} [AddCommGroup V] [Module ℂ V]
    {F : A → Set V} {s : Finset A} {f : A → V} (hf : ∀ i ∈ s, f i ∈ F i) :
    span ℂ (f '' (s : Set A)) ≤ familySpan F s := by
  apply span_le.mpr
  rintro _ ⟨i, hi, rfl⟩
  apply subset_span
  exact Set.mem_iUnion₂.mpr ⟨i, hi, hf i hi⟩

lemma finrank_image_li {A V : Type*} [AddCommGroup V] [Module ℂ V]
    {s : Finset A} {f : A → V} (hf : LinearIndepOn ℂ f (s : Set A)) :
    finrank ℂ (span ℂ (f '' (s : Set A))) = s.card := by
  classical
  rw [← show Set.range (fun i : ↥s => f i) = f '' (s : Set A) by
    ext x; exact ⟨fun ⟨i, hi⟩ => ⟨i, i.property, hi⟩, fun ⟨i, hi, he⟩ => ⟨⟨i, hi⟩, he⟩⟩]
  rw [finrank_span_eq_card (show LinearIndependent ℂ (fun i : ↥s => f i) from hf)]
  simp

lemma rado_glue {A V : Type*} [AddCommGroup V] [Module ℂ V] [DecidableEq A]
    {F : A → Set V} {s u : Finset A} (hus : u ⊆ s) {f : A → V} (hf : ∀ i ∈ u, f i ∈ F i)
    (hli : LinearIndepOn ℂ f (u : Set A))
    (h : ∃ g : A → V ⧸ span ℂ (f '' (u : Set A)),
      (∀ i ∈ s \ u, g i ∈ (span ℂ (f '' (u : Set A))).mkQ '' F i) ∧
        LinearIndepOn ℂ g ((s \ u : Finset A) : Set A)) :
    ∃ z : A → V, (∀ i ∈ s, z i ∈ F i) ∧ LinearIndepOn ℂ z (s : Set A) := by
  rcases h with ⟨g, hg, hgl⟩
  let P := span ℂ (f '' (u : Set A))
  have hex (i : A) (hi : i ∈ s \ u) : ∃ x ∈ F i, P.mkQ x = g i := hg i hi
  choose w hw he using hex
  let z : A → V := fun i => if hi : i ∈ s \ u then w i hi else f i
  have hz (i : A) (hi : i ∈ (u : Set A)) : z i = f i := by
    exact dif_neg (fun h => (Finset.mem_sdiff.mp h).2 hi)
  have himg : z '' (u : Set A) = f '' (u : Set A) := Set.image_congr hz
  refine ⟨z, ?_, ?_⟩
  · intro i hi
    by_cases hu : i ∈ u
    · rw [hz i hu]; exact hf i hu
    · have hs : i ∈ s \ u := Finset.mem_sdiff.mpr ⟨hi, hu⟩
      simpa only [z, dif_pos hs] using hw i hs
  · have hlz : LinearIndepOn ℂ z (u : Set A) := hli.congr (fun i hi => (hz i hi).symm)
    have hq : LinearIndepOn ℂ (P.mkQ ∘ z) ((s \ u : Finset A) : Set A) := by
      apply hgl.congr
      intro i hi
      have hi' : i ∈ s \ u := hi
      change g i = P.mkQ (z i)
      rw [show z i = w i hi' from dif_pos hi', he i hi']
    rw [← Finset.union_sdiff_of_subset hus, Finset.coe_union]
    have hq' : LinearIndepOn ℂ ((span ℂ (z '' (u : Set A))).mkQ ∘ z) ((s \ u : Finset A) : Set A) := by
      rw [himg]; exact hq
    exact hlz.union_of_quotient hq'

set_option maxHeartbeats 1000000 in
lemma rado_aux {A : Type*} (m : ℕ) : ∀ {V : Type v} [AddCommGroup V] [Module ℂ V]
    [Module.Finite ℂ V] (s : Finset A), s.card = m → ∀ (F : A → Set V),
    (∀ t : Finset A, t ⊆ s → t.card ≤ finrank ℂ (familySpan F t)) →
    ∃ f : A → V, (∀ i ∈ s, f i ∈ F i) ∧ LinearIndepOn ℂ f (s : Set A) := by
  classical
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro V _ _ _ s hs F h
    by_cases hse : s = ∅
    · subst s; exact ⟨0, by simp, by simp⟩
    have hsne : s.Nonempty := Finset.nonempty_iff_ne_empty.mpr hse
    suffices hex : ∃ u : Finset A, u ⊆ s ∧ u.Nonempty ∧
        ∃ f : A → V, (∀ i ∈ u, f i ∈ F i) ∧ LinearIndepOn ℂ f (u : Set A) ∧
          ∀ t : Finset A, t ⊆ s \ u → t.card + u.card ≤
            finrank ℂ (familySpan F t ⊔ span ℂ (f '' (u : Set A)) : Submodule ℂ V) by
      rcases hex with ⟨u, hus, hune, f, hf, hli, hb⟩
      let P := span ℂ (f '' (u : Set A))
      apply rado_glue hus hf hli
      apply ih (s \ u).card (by rw [Finset.card_sdiff_of_subset hus, ← hs]; have := hune.card_pos; have := Finset.card_le_card hus; omega) (s \ u) rfl
      intro t ht
      rw [familySpan_image]
      have ha := spanFinrank_map_mkQ P (familySpan F t)
      have hc := finrank_image_li hli
      have hd := hb t ht
      dsimp [P] at ha ⊢
      omega
    by_cases htight : ∃ u : Finset A, u ⊂ s ∧ u.Nonempty ∧ finrank ℂ (familySpan F u) = u.card
    · rcases htight with ⟨u, hus, hune, hu⟩
      have hus' := hus.le
      rcases ih u.card (hs ▸ Finset.card_lt_card hus) u rfl F (fun t ht => h t (ht.trans hus')) with ⟨f, hf, hli⟩
      refine ⟨u, hus', hune, f, hf, hli, ?_⟩
      have he : span ℂ (f '' (u : Set A)) = familySpan F u :=
        Submodule.eq_of_le_of_finrank_le (span_image_le_familySpan hf) (by rw [finrank_image_li hli, hu])
      intro t ht
      have hdis : Disjoint t u := Finset.disjoint_left.mpr fun i hi hu => (Finset.mem_sdiff.mp (ht hi)).2 hu
      rw [he, ← familySpan_union, ← Finset.card_union_of_disjoint hdis]
      exact h _ (Finset.union_subset (ht.trans Finset.sdiff_subset) hus')
    · obtain ⟨a, ha⟩ := hsne
      have hh := h {a} (Finset.singleton_subset_iff.mpr ha)
      have hex : ∃ x ∈ F a, x ≠ 0 := by
        by_contra! hn
        have hbot : familySpan F {a} = ⊥ := by
          apply le_antisymm _ bot_le
          apply span_le.mpr
          simpa [Set.subset_def] using hn
        simp [hbot] at hh
      obtain ⟨x, hx, hx0⟩ := hex
      let f : A → V := fun _ => x
      have hli : LinearIndepOn ℂ f ({a} : Finset A) := by
        apply linearIndepOn_finset_iff.mpr
        intro g hg i hi
        simp only [Finset.sum_singleton, f, smul_eq_zero, hx0, or_false] at hg
        simpa using (Finset.mem_singleton.mp hi ▸ hg)
      refine ⟨{a}, Finset.singleton_subset_iff.mpr ha, Finset.singleton_nonempty _, f, ?_, hli, ?_⟩
      · simp [f, hx]
      intro t ht
      by_cases he : t = ∅
      · subst t
        have hc := finrank_image_li hli
        have hb := Submodule.finrank_mono (le_sup_right : span ℂ (f '' ({a} : Finset A)) ≤ familySpan F ∅ ⊔ span ℂ (f '' ({a} : Finset A)))
        rw [Finset.card_empty, zero_add, ← hc]
        exact hb
      have hts : t ⊂ s := by
        apply Finset.ssubset_iff_subset_ne.mpr
        exact ⟨ht.trans Finset.sdiff_subset, fun hts => (Finset.mem_sdiff.mp (ht (hts ▸ ha))).2 (Finset.mem_singleton_self _)⟩
      have hh' := h t hts.le
      have hn : finrank ℂ (familySpan F t) ≠ t.card := fun e => htight ⟨t, hts, Finset.nonempty_iff_ne_empty.mpr he, e⟩
      have hb := Submodule.finrank_mono (le_sup_left : familySpan F t ≤ familySpan F t ⊔ span ℂ (f '' ({a} : Finset A)))
      simp only [Finset.card_singleton]
      omega

lemma simultaneous {σ T : Type*} [Fintype T] (p : T → MvPolynomial σ ℂ) (hp : ∀ i, p i ≠ 0) :
    ∃ x : σ → ℂ, ∀ i, eval x (p i) ≠ 0 := by
  classical
  have hp' : (∏ i, p i) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hp i
  obtain ⟨x, hx⟩ : ∃ x : σ → ℂ, eval x (∏ i, p i) ≠ 0 := by
    by_contra! h
    exact hp' (MvPolynomial.funext (q := 0) fun y => by simpa using h y)
  refine ⟨x, ?_⟩
  rw [map_prod] at hx
  exact fun i => Finset.prod_ne_zero_iff.mp hx i (mem_univ _)

lemma eval_pcoord {σ D : Type*} [Fintype D] [DecidableEq D]
    (L : (D → ℂ) →ₗ[ℂ] ℂ) (z : D → MvPolynomial σ ℂ) (x : σ → ℂ) :
    eval x (∑ d, C (L (Pi.single d 1)) * z d) = L (fun d => eval x (z d)) := by
  have he : (fun d => eval x (z d)) = ∑ d, (eval x (z d)) • Pi.single d (1 : ℂ) := by
    ext d
    simp [Pi.single_apply, mul_ite]
  rw [he]
  simp [map_sum, map_smul, smul_eq_mul, mul_comm]

lemma determinant_test {σ D I : Type*} [Fintype D] [Fintype I]
    (z : I → D → MvPolynomial σ ℂ)
    (hw : ∃ x : σ → ℂ, LinearIndependent ℂ (fun i d => eval x (z i d))) :
    ∃ p : MvPolynomial σ ℂ, p ≠ 0 ∧ ∀ x : σ → ℂ, eval x p ≠ 0 →
      LinearIndependent ℂ (fun i d => eval x (z i d)) := by
  classical
  obtain ⟨x, hx⟩ := hw
  let b := Pi.basisFun ℂ I
  let f := b.constr ℂ (fun i d => eval x (z i d))
  have hf : f.ker = ⊥ := LinearMap.ker_eq_bot'.mpr fun w hw => by
    have hh := b.sum_repr w
    have he := congrArg f hh
    simp only [map_sum, map_smul, f, Basis.constr_basis] at he
    rw [show (b.constr ℂ (fun i d => eval x (z i d))) w = 0 from hw] at he
    have h := Fintype.linearIndependent_iff.mp hx _ he
    rw [← hh]
    simp [h]
  obtain ⟨g, hg⟩ := f.exists_leftInverse_of_injective hf
  let L : I → (D → ℂ) →ₗ[ℂ] ℂ := fun i => (LinearMap.proj i).comp g
  let M : Matrix I I (MvPolynomial σ ℂ) := Matrix.of fun i j => ∑ d, C (L j (Pi.single d 1)) * z i d
  have he (y : σ → ℂ) : M.map (eval y) = Matrix.of (fun i j => g (fun d => eval y (z i d)) j) := by
    ext i j
    exact eval_pcoord (L j) (z i) y
  have hdet (y : σ → ℂ) : eval y M.det = (M.map (eval y)).det := by
    simp [RingHom.map_det]
  refine ⟨M.det, ?_, ?_⟩
  · have hI : M.map (eval x) = 1 := by
      rw [he]
      ext i j
      have hgg := LinearMap.congr_fun hg (b i)
      simp only [LinearMap.comp_apply, LinearMap.id_apply, f, Basis.constr_basis] at hgg
      rw [Matrix.of_apply, hgg]
      simp [b, Matrix.one_apply, Pi.single_apply, eq_comm]
    intro h0
    have h := hdet x
    rw [hI, h0, Matrix.det_one, map_zero] at h
    exact zero_ne_one h
  · intro y hy
    have h := Matrix.linearIndependent_rows_of_det_ne_zero (A := M.map (eval y)) (hdet y ▸ hy)
    rw [he] at h
    exact LinearIndependent.of_comp g (show LinearIndependent ℂ (g ∘ (fun i d => eval y (z i d))) from h)

lemma rank_test {σ D I : Type*} [Fintype D] (z : I → D → MvPolynomial σ ℂ) (m : ℕ)
    (h : ∃ x : σ → ℂ, m ≤ finrank ℂ (span ℂ (Set.range (fun i d => eval x (z i d))))) :
    ∃ p : MvPolynomial σ ℂ, p ≠ 0 ∧ ∀ x : σ → ℂ, eval x p ≠ 0 →
      m ≤ finrank ℂ (span ℂ (Set.range (fun i d => eval x (z i d)))) := by
  classical
  obtain ⟨x, hx⟩ := h
  let f : I → D → ℂ := fun i d => eval x (z i d)
  obtain ⟨g, hg, -, hli⟩ := Submodule.exists_fun_fin_finrank_span_eq ℂ (Set.range f)
  choose a ha using hg
  let b : Fin m → I := fun i => a (Fin.castLE hx i)
  have he : (fun i : Fin m => f (b i)) = g ∘ Fin.castLE hx := funext fun i => ha (Fin.castLE hx i)
  have hli' : LinearIndependent ℂ (fun i : Fin m => f (b i)) := by
    rw [he]
    exact hli.comp (Fin.castLE hx) (Fin.castLE_injective hx)
  obtain ⟨p, hp, hp'⟩ := determinant_test (z ∘ b) ⟨x, hli'⟩
  refine ⟨p, hp, fun y hy => ?_⟩
  have hle : span ℂ (Set.range (fun i : Fin m => fun d => eval y (z (b i) d))) ≤
      span ℂ (Set.range (fun i : I => fun d => eval y (z i d))) :=
    span_mono (by rintro _ ⟨i, rfl⟩; exact ⟨b i, rfl⟩)
  have hh := Submodule.finrank_mono hle
  have hl : LinearIndependent ℂ (fun (i : Fin m) d => eval y (z (b i) d)) := hp' y hy
  rw [finrank_span_eq_card hl, Fintype.card_fin] at hh
  exact hh

abbrev flat {R : Type*} {n : ℕ} (A : Matrix (Fin n) (Fin n) R) : Fin n × Fin n → R := fun ij => A ij.1 ij.2

abbrev flatten (n : ℕ) : Mat n ≃ₗ[ℂ] (Fin n × Fin n → ℂ) :=
  { toFun := flat
    invFun := fun f => Matrix.of fun i j => f (i,j)
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }

lemma flat_li_iff {n : ℕ} {I : Type*} (f : I → Mat n) :
    LinearIndependent ℂ (flat ∘ f) ↔ LinearIndependent ℂ f :=
  ⟨fun h => LinearIndependent.of_comp (flatten n).toLinearMap h,
    fun h => h.map' (flatten n).toLinearMap (LinearMap.ker_eq_bot.mpr (flatten n).injective)⟩

lemma flat_rank {n : ℕ} {I : Type*} (f : I → Mat n) :
    finrank ℂ (span ℂ (Set.range (flat ∘ f))) = finrank ℂ (span ℂ (Set.range f)) := by
  let e := flatten n
  have he : Set.range (flat ∘ f) = e.toLinearMap '' Set.range f := (Set.range_comp e.toLinearMap f)
  rw [he, ← Submodule.map_span]
  exact (e.submoduleMap (span ℂ (Set.range f))).symm.finrank_eq

abbrev fromPoint {n k : ℕ} (x : Fin k × Fin n → ℂ) : Fin k → Vec n := fun i l => x (i,l)
noncomputable abbrev polyOuter {n k : ℕ} (v : Fin k → Vec n) (i j : Fin k) : Fin n × Fin n → MvPolynomial (Fin k × Fin n) ℂ :=
  fun ij => X (i,ij.1) * C (v j ij.2)

lemma span_outer {k n : ℕ} (u v : Fin k → Vec n) (s : Finset (Edge k)) :
    Set.range (fun p : {p : Fin k × Fin k // allowed s p.1 p.2} => outer (u p.val.1) (v p.val.2)) = tensors u v s := by
  ext a
  constructor
  · rintro ⟨⟨⟨i,j⟩,h⟩,rfl⟩; exact ⟨i,j,h,rfl⟩
  · rintro ⟨i,j,h,rfl⟩; exact ⟨⟨(i,j),h⟩,rfl⟩

lemma generic_ranks {n k : ℕ} (v : Fin k → Vec n)
    (hw : ∀ s : Finset (Edge k), ∃ u : Fin k → Vec n, k+s.card ≤ finrank ℂ (span ℂ (tensors u v s))) :
    ∃ u : Fin k → Vec n, ∀ s : Finset (Edge k), k+s.card ≤ finrank ℂ (span ℂ (tensors u v s)) := by
  classical
  have he (s : Finset (Edge k)) (x : Fin k × Fin n → ℂ) :
      finrank ℂ (span ℂ (Set.range (fun (p : {p : Fin k × Fin k // allowed s p.1 p.2}) ij =>
      eval x (polyOuter v p.val.1 p.val.2 ij)))) = finrank ℂ (span ℂ (tensors (fromPoint x) v s)) := by
    let f := fun p : {p : Fin k × Fin k // allowed s p.1 p.2} => outer (fromPoint x p.val.1) (v p.val.2)
    have hf : (fun (p : {p : Fin k × Fin k // allowed s p.1 p.2}) ij =>
      eval x (polyOuter v p.val.1 p.val.2 ij)) = flat ∘ f := by
      funext p ij
      simp [polyOuter, f]
    rw [hf, flat_rank]
    exact congrArg (fun t : Set (Mat n) => finrank ℂ (span ℂ t)) (span_outer _ _ _)
  have hh (s : Finset (Edge k)) := rank_test (fun (p : {p : Fin k × Fin k // allowed s p.1 p.2}) => polyOuter v p.val.1 p.val.2) (k+s.card)
    (by obtain ⟨u, hu⟩ := hw s; exact ⟨fun ij => u ij.1 ij.2, by rw [he]; exact hu⟩)
  choose p hp hp' using hh
  obtain ⟨x, hx⟩ := simultaneous p hp
  exact ⟨fromPoint x, fun s => he s x ▸ hp' s x (hx s)⟩

abbrev oriented {k : ℕ} (o : Edge k → Bool) (p : Edge k) : Fin k × Fin k :=
  if o p then p.val else p.val.swap

abbrev tFamily {n k : ℕ} (u v : Fin k → Vec n) (o : Edge k → Bool) : Fin k ⊕ Edge k → Mat n :=
  Sum.elim (fun i => outer (u i) (v i)) (fun p => outer (u (oriented o p).1) (v (oriented o p).2))

abbrev withOne {n : ℕ} {J : Type*} (f : J → Mat n) : Unit ⊕ J → Mat n := Sum.elim (fun _ => 1) f

lemma choose_orientation {n k : ℕ} {u v : Fin k → Vec n}
    (h : ∀ s : Finset (Edge k), k+s.card ≤ finrank ℂ (span ℂ (tensors u v s))) :
    ∃ o : Edge k → Bool, LinearIndependent ℂ (tFamily u v o) := by
  classical
  let f : Fin k → Mat n := fun i => outer (u i) (v i)
  let P := span ℂ (Set.range f)
  let E : Edge k → Set (Mat n) := fun p => {outer (u p.val.1) (v p.val.2), outer (u p.val.2) (v p.val.1)}
  have hsp (s : Finset (Edge k)) : familySpan E s ⊔ P = span ℂ (tensors u v s) := by
    unfold familySpan P
    rw [← span_union]
    congr 1
    ext A
    simp only [Set.mem_union, Set.mem_iUnion, Set.mem_range]
    constructor
    · rintro (⟨p,hp,hp' | hp'⟩ | ⟨i,hi⟩)
      · exact ⟨_,_,Or.inr ⟨p,hp,Or.inl rfl⟩,hp'⟩
      · exact ⟨_,_,Or.inr ⟨p,hp,Or.inr rfl⟩,hp'⟩
      · exact ⟨i,i,Or.inl rfl,hi.symm⟩
    · rintro ⟨i,j,rfl | ⟨p,hp,hp' | hp'⟩,hA⟩
      · exact Or.inr ⟨i,hA.symm⟩
      · obtain ⟨rfl,rfl⟩ := Prod.ext_iff.mp hp'
        exact Or.inl ⟨p,hp,Or.inl hA⟩
      · obtain ⟨rfl,rfl⟩ := Prod.ext_iff.mp hp'
        exact Or.inl ⟨p,hp,Or.inr hA⟩
  have hP : k ≤ finrank ℂ P := by
    have hh := h ∅
    have hempty : familySpan E ∅ = ⊥ := by unfold familySpan; simp [Finset.coe_empty]
    rw [← hsp, hempty, bot_sup_eq, Finset.card_empty, add_zero] at hh
    exact hh
  have hli : LinearIndependent ℂ f := by
    apply linearIndependent_iff_card_le_finrank_span.mpr
    change Fintype.card (Fin k) ≤ finrank ℂ P
    simpa using hP
  have he : finrank ℂ P = k := by simpa [P] using finrank_span_eq_card hli
  let s : Finset (Edge k) := Finset.univ
  obtain ⟨g,hg,hgl⟩ := rado_aux s.card s rfl (fun p => P.mkQ '' E p) (by
    intro t ht
    rw [familySpan_image]
    have hh := h t
    have hdd := spanFinrank_map_mkQ P (familySpan E t)
    rw [he, hsp] at hdd
    omega)
  have ho (p : Edge k) : ∃ b : Bool, P.mkQ (tFamily u v (fun _ => b) (Sum.inr p)) = g p := by
    obtain ⟨x, hx, he⟩ := hg p (mem_univ _)
    have hcase : x = outer (u p.val.1) (v p.val.2) ∨ x = outer (u p.val.2) (v p.val.1) := by simpa [E] using hx
    rcases hcase with rfl | rfl
    · exact ⟨true,he⟩
    · exact ⟨false,he⟩
  choose o ho using ho
  refine ⟨o, ?_⟩
  apply LinearIndependent.sumElim_of_quotient (linearIndependent_span hli)
  change LinearIndependent ℂ (P.mkQ ∘ (fun p => outer (u (oriented o p).1) (v (oriented o p).2)))
  have hge : LinearIndependent ℂ g := by simpa [s] using hgl
  rwa [show P.mkQ ∘ (fun p => outer (u (oriented o p).1) (v (oriented o p).2)) = g from funext ho]

lemma sum_unit_li {J V : Type*} [AddCommGroup V] [Module ℂ V] {f : J → V} (hf : LinearIndependent ℂ f)
    {x : V} (hx : x ∉ span ℂ (Set.range f)) : LinearIndependent ℂ (Sum.elim (fun _ : Unit => x) f) := by
  have hx0 : x ≠ 0 := fun h => hx (h.symm ▸ zero_mem _)
  have hl : LinearIndependent ℂ (fun _ : Unit => x) := linearIndependent_unique_iff.mpr hx0
  have he : Set.range (fun _ : Unit => x) = {x} := by simp
  apply hl.sum_type hf
  rw [he]
  exact (Submodule.disjoint_span_singleton.mpr fun h => (hx h).elim).symm

lemma invertible_outside {n : ℕ} {J : Type} [Fintype J] {f : J → Mat n} (hf : LinearIndependent ℂ f)
    (hc : Fintype.card J < finrank ℂ (Mat n)) :
    ∃ A : (Mat n)ˣ, LinearIndependent ℂ (Sum.elim (fun _ : Unit => (A : Mat n)) f) := by
  classical
  have ht : span ℂ (Set.range f) ≠ ⊤ := by
    intro he
    have h := finrank_span_eq_card hf
    rw [he, finrank_top] at h
    omega
  obtain ⟨A, hA⟩ : ∃ A : Mat n, A ∉ span ℂ (Set.range f) := by
    by_contra! h
    exact ht (eq_top_iff.mpr (fun x _ => h x))
  let z : Unit ⊕ J → Fin n × Fin n → MvPolynomial (Fin n × Fin n) ℂ :=
    Sum.elim (fun _ ij => X ij) (fun j ij => C (flat (f j) ij))
  have he (x : Fin n × Fin n → ℂ) : (fun i d => eval x (z i d)) =
      flat ∘ Sum.elim (fun _ : Unit => Matrix.of fun i j => x (i,j)) f := by
    funext i d
    cases i <;> simp [z]
  obtain ⟨p,hp,hp'⟩ := determinant_test z ⟨flat A, by rw [he]; exact (flat_li_iff _).mpr (sum_unit_li hf hA)⟩
  obtain ⟨B, hB⟩ : ∃ B : (Mat n)ˣ, eval (flat (B : Mat n)) p ≠ 0 := by
    by_contra! h
    exact hp (MvPolynomial.eq_of_eval_eq_on_gl (q := 0) fun g => by simpa using h g)
  have hb := hp' _ hB
  rw [he] at hb
  exact ⟨B, (flat_li_iff _).mp hb⟩

lemma outer_mul {n : ℕ} (u v w z : Vec n) : outer u v * outer w z = (v ⬝ᵥ w) • outer u z := by
  ext i j
  simp only [outer, Matrix.mul_apply, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, dotProduct, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro l _
  ring

lemma mul_outer {n : ℕ} (A : Mat n) (u v : Vec n) : A * outer u v = outer (A *ᵥ u) v := by
  ext i j
  simp [outer, Matrix.mul_apply, Matrix.mulVec, dotProduct, Finset.sum_mul, mul_assoc]

lemma append_identity {n k : ℕ} {u v : Fin k → Vec n} {o : Edge k → Bool}
    (hf : LinearIndependent ℂ (tFamily u v o))
    (hc : Fintype.card (Fin k ⊕ Edge k) < finrank ℂ (Mat n)) :
    ∃ w : Fin k → Vec n, LinearIndependent ℂ (withOne (tFamily w v o)) := by
  obtain ⟨A, hA⟩ := invertible_outside hf hc
  let B : Mat n := ↑(A⁻¹)
  let L : Mat n →ₗ[ℂ] Mat n := LinearMap.mulLeft ℂ B
  have hL : Function.Injective L := by
    intro x y h
    have he := congrArg (fun X : Mat n => (A : Mat n) * X) h
    change (A : Mat n) * (B * x) = (A : Mat n) * (B * y) at he
    simpa only [← mul_assoc, B, Units.mul_inv, one_mul] using he
  refine ⟨fun i => B *ᵥ u i, ?_⟩
  have hli := hA.map' L (LinearMap.ker_eq_bot.mpr hL)
  have he : L ∘ Sum.elim (fun _ : Unit => (A : Mat n)) (tFamily u v o) =
      withOne (tFamily (fun i => B *ᵥ u i) v o) := by
    funext e
    rcases e with a | (i | p)
    · change B * (A : Mat n) = 1
      exact A.inv_mul
    · exact mul_outer _ _ _
    · exact mul_outer _ _ _
  rwa [he] at hli

lemma ensure_pairings {n k : ℕ} (v : Fin k → Vec n) (a : Fin n) (hv : ∀ i, v i a ≠ 0) (o : Edge k → Bool)
    (hw : ∃ w, LinearIndependent ℂ (withOne (tFamily w v o))) :
    ∃ w : Fin k → Vec n, LinearIndependent ℂ (withOne (tFamily w v o)) ∧ ∀ i j, v i ⬝ᵥ w j ≠ 0 := by
  classical
  let z : Idx k → Fin n × Fin n → MvPolynomial (Fin k × Fin n) ℂ :=
    Sum.elim (fun _ ij => C (flat (1 : Mat n) ij))
      (Sum.elim (fun i => polyOuter v i i) (fun p => polyOuter v (oriented o p).1 (oriented o p).2))
  have he (x : Fin k × Fin n → ℂ) : (fun i d => eval x (z i d)) = flat ∘ withOne (tFamily (fromPoint x) v o) := by
    funext i d
    rcases i with i | (i | i) <;> simp [z, polyOuter]
  obtain ⟨w, hw⟩ := hw
  obtain ⟨p,hp,hp'⟩ := determinant_test z ⟨fun ij => w ij.1 ij.2, by rw [he]; exact (flat_li_iff _).mpr hw⟩
  let q : Fin k × Fin k → MvPolynomial (Fin k × Fin n) ℂ := fun ij => ∑ l, C (v ij.1 l) * X (ij.2,l)
  have hq (i j : Fin k) : q (i,j) ≠ 0 := by
    let x : Fin k × Fin n → ℂ := fun p => if p.2 = a then 1 else 0
    have h : eval x (q (i,j)) = v i a := by simp [q, x, mul_ite]
    intro h0
    rw [h0, map_zero] at h
    exact hv i h.symm
  obtain ⟨x, hx⟩ := simultaneous (Sum.elim (fun _ : Unit => p) q) (by rintro (b|⟨i,j⟩); exact hp; exact hq i j)
  have hh := hp' x (hx (Sum.inl ()))
  rw [he] at hh
  refine ⟨fromPoint x, (flat_li_iff _).mp hh, fun i j => ?_⟩
  have heval : eval x (q (i,j)) = v i ⬝ᵥ fromPoint x j := by simp [q, dotProduct]
  rw [← heval]
  exact hx (Sum.inr (i,j))

lemma finish {n k : ℕ} {u v : Fin k → Vec n} {o : Edge k → Bool}
    (hcard : Fintype.card (Idx k) = finrank ℂ (Mat n))
    (hb : LinearIndependent ℂ (withOne (tFamily u v o)))
    (hne : ∀ i j, v i ⬝ᵥ u j ≠ 0) :
    ∃ M : Fin k → Mat n, (∀ i, M i*M i = 1) ∧ LinearIndependent ℂ (products M o) ∧
      span ℂ (Set.range (products M o)) = ⊤ := by
  classical
  let c : Fin k → ℂ := fun i => 2 / (v i ⬝ᵥ u i)
  have hc (i : Fin k) : c i ≠ 0 := div_ne_zero (by norm_num) (hne i i)
  let M : Fin k → Mat n := fun i => 1 - c i • outer (u i) (v i)
  have hmul (i j : Fin k) : M i * M j = M i + M j - 1 +
      (c i * c j * (v i ⬝ᵥ u j)) • outer (u i) (v j) := by
    simp only [M, sub_mul, mul_sub, one_mul, mul_one, Algebra.smul_mul_assoc,
      Algebra.mul_smul_comm, outer_mul, smul_smul]
    module
  have hinv (i : Fin k) : M i * M i = 1 := by
    rw [hmul]
    have hci : c i * c i * (v i ⬝ᵥ u i) = c i + c i := by
      have hh : c i * (v i ⬝ᵥ u i) = 2 := div_mul_cancel₀ _ (hne i i)
      rw [mul_assoc, hh]
      ring
    rw [hci]
    simp only [M, add_smul]
    abel
  let P := span ℂ (Set.range (products M o))
  have h1 : (1 : Mat n) ∈ P := subset_span ⟨Sum.inl (), rfl⟩
  have hM (i : Fin k) : M i ∈ P := subset_span ⟨Sum.inr (Sum.inl i), rfl⟩
  have hdiag (i : Fin k) : outer (u i) (v i) ∈ P := by
    have h := P.sub_mem h1 (hM i)
    have he : (1 : Mat n) - M i = c i • outer (u i) (v i) := by simp [M]
    rw [he] at h
    exact (Submodule.smul_mem_iff _ (hc i)).mp h
  have hoff (p : Edge k) : outer (u (oriented o p).1) (v (oriented o p).2) ∈ P := by
    let i := (oriented o p).1
    let j := (oriented o p).2
    have hp : M i * M j ∈ P := by
      apply subset_span
      refine ⟨Sum.inr (Sum.inr p), ?_⟩
      cases h : o p <;> simp [products, i, j, oriented, h]
    rw [hmul] at hp
    have hh := P.sub_mem hp (P.sub_mem (P.add_mem (hM i) (hM j)) h1)
    rw [add_sub_cancel_left] at hh
    exact (Submodule.smul_mem_iff _ (mul_ne_zero (mul_ne_zero (hc i) (hc j)) (hne i j))).mp hh
  have hspan : span ℂ (Set.range (withOne (tFamily u v o))) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_span_eq_card hb]
    exact hcard
  have hsp : P = ⊤ := by
    rw [eq_top_iff, ← hspan]
    apply span_le.mpr
    rintro _ ⟨(x|i|p), rfl⟩
    · exact h1
    · exact hdiag i
    · exact hoff p
  exact ⟨M, hinv, linearIndependent_of_top_le_span_of_card_eq_finrank (by change ⊤ ≤ P; rw [hsp]) hcard, hsp⟩

lemma zero_case : ∃ (M : Fin 0 → Mat 1) (o : Edge 0 → Bool),
    (∀ i, M i * M i = 1) ∧ LinearIndependent ℂ (products M o) ∧
      span ℂ (Set.range (products M o)) = ⊤ := by
  classical
  let M : Fin 0 → Mat 1 := Fin.elim0
  let o : Edge 0 → Bool := fun p => Fin.elim0 p.val.1
  have hl : LinearIndependent ℂ (products M o) := by
    have h : Function.Injective (fun _ : Idx 0 => ()) := by
      intro x y _
      rcases x with x | (i | p) <;> rcases y with y | (j | q)
      all_goals first | apply congrArg Sum.inl; exact Subsingleton.elim _ _ | exact Fin.elim0 i | exact Fin.elim0 j | exact Fin.elim0 p.val.1 | exact Fin.elim0 q.val.1
    have hli : LinearIndependent ℂ (fun _ : Unit => (1 : Mat 1)) := linearIndependent_unique_iff.mpr one_ne_zero
    have hh := hli.comp _ h
    have he : (fun _ : Unit => (1 : Mat 1)) ∘ (fun _ : Idx 0 => ()) = products M o := by
      funext i
      rcases i with x | (i | p)
      · rfl
      · exact Fin.elim0 i
      · exact Fin.elim0 p.val.1
    rwa [he] at hh
  refine ⟨M, o, fun i => Fin.elim0 i, hl, ?_⟩
  apply Submodule.eq_top_of_finrank_eq
  rw [finrank_span_eq_card hl]
  simp [Idx, Module.finrank_matrix]

end OMA.S_mo_341854

open OMA.S_mo_341854

theorem OMA.solution : type_of% @OMA.S_mo_341854.main := by
  classical
  intro n k h
  obtain ⟨hx,hy⟩ := eq_arith h
  by_cases hn : 2 ≤ n
  · obtain ⟨hk,hk'⟩ := eq_bounds hx hy hn
    let v : Fin k → Vec n := fun j l => (j.val : ℂ)^l.val
    obtain ⟨u, hu⟩ := generic_ranks v (specialization hn hk hk' hx hy)
    obtain ⟨o, ho⟩ := choose_orientation hu
    have hs : Fintype.card (Fin k ⊕ Edge k) < finrank ℂ (Mat n) := by
      rw [Fintype.card_sum, Fintype.card_fin, edge_card, matrix_finrank, hx]
      omega
    have hc : Fintype.card (Idx k) = finrank ℂ (Mat n) := by
      simp only [Idx, Fintype.card_sum, Fintype.card_unit, Fintype.card_fin, edge_card, matrix_finrank, hx]
      omega
    let a : Fin n := ⟨0, by omega⟩
    obtain ⟨w, hw, hpair⟩ := ensure_pairings v a (fun i => by simp [v,a]) o (append_identity ho hs)
    obtain ⟨M,hM,hli,hsp⟩ := finish hc hw hpair
    exact ⟨M,o,hM,hli,hsp⟩
  · have hn0 : n ≠ 0 := by
      intro he
      subst n
      change 0 = 1 + k*(k+1)/2 at h
      omega
    have hn1 : n = 1 := by omega
    subst n
    have hk : k = 0 := by norm_num at hx; omega
    subst k
    exact zero_case
