import OMAStatements.S_mo_288072

namespace OMA.S_mo_288072.Disproof

private def DependsOn (f : (ℕ → Bool) → ZMod 2) (n : ℕ) : Prop :=
  ∀ x y : ℕ → Bool, (∀ i < n, x i = y i) → f x = f y

private lemma dependsOn_mono {f : (ℕ → Bool) → ZMod 2} {m n : ℕ}
    (hmn : m ≤ n) (hf : DependsOn f m) : DependsOn f n :=
  fun x y h => hf x y (fun i hi => h i (lt_of_lt_of_le hi hmn))

private def clopenSubring : Subring ((ℕ → Bool) → ZMod 2) where
  carrier := { f | ∃ n, DependsOn f n }
  mul_mem' := by
    rintro f g ⟨m, hm⟩ ⟨n, hn⟩
    refine ⟨max m n, fun x y h => ?_⟩
    show f x * g x = f y * g y
    rw [hm x y (fun i hi => h i (lt_of_lt_of_le hi (le_max_left m n))),
        hn x y (fun i hi => h i (lt_of_lt_of_le hi (le_max_right m n)))]
  one_mem' := ⟨0, fun _ _ _ => rfl⟩
  add_mem' := by
    rintro f g ⟨m, hm⟩ ⟨n, hn⟩
    refine ⟨max m n, fun x y h => ?_⟩
    show f x + g x = f y + g y
    rw [hm x y (fun i hi => h i (lt_of_lt_of_le hi (le_max_left m n))),
        hn x y (fun i hi => h i (lt_of_lt_of_le hi (le_max_right m n)))]
  zero_mem' := ⟨0, fun _ _ _ => rfl⟩
  neg_mem' := by
    rintro f ⟨n, hn⟩
    refine ⟨n, fun x y h => ?_⟩
    show -f x = -f y
    rw [hn x y h]

private def DyadicRing : Type := clopenSubring

private local instance : CommRing DyadicRing := inferInstanceAs (CommRing clopenSubring)

private def valFun (f : DyadicRing) : (ℕ → Bool) → ZMod 2 := f.1

private lemma dyadic_ext {f g : DyadicRing} (h : ∀ x, valFun f x = valFun g x) : f = g :=
  Subtype.ext (funext h)

private lemma dyadic_depends (f : DyadicRing) : ∃ n, DependsOn (valFun f) n := f.2

private lemma dyadic_mul_idem (f : DyadicRing) : f * 1 * f = f := by
  apply dyadic_ext
  intro x
  change valFun f x * 1 * valFun f x = valFun f x
  generalize valFun f x = a
  fin_cases a <;> rfl

private def extend {n : ℕ} (v : Fin n → Bool) : ℕ → Bool :=
  fun i => if h : i < n then v ⟨i, h⟩ else false

private noncomputable def avg (f : (ℕ → Bool) → ZMod 2) (n : ℕ) : ℝ :=
  ((Finset.univ.filter (fun v : Fin n → Bool => f (extend v) ≠ 0)).card : ℝ) / (2 : ℝ) ^ n

private def splitFin (n : ℕ) : (Fin (n + 1) → Bool) ≃ (Fin n → Bool) × Bool where
  toFun v := (fun i => v i.castSucc, v (Fin.last n))
  invFun p := Fin.snoc p.1 p.2
  left_inv v := by
    funext j
    refine Fin.lastCases ?_ ?_ j
    · simp
    · intro i
      simp
  right_inv p := by
    ext i
    · simp
    · simp

private lemma extend_split {n : ℕ} (v : Fin (n + 1) → Bool) (i : ℕ) (hi : i < n) :
    extend v i = extend (fun j : Fin n => v j.castSucc) i := by
  have hi' : i < n + 1 := Nat.lt_succ_of_lt hi
  simp [extend, hi, hi']

private lemma avg_succ {f : (ℕ → Bool) → ZMod 2} {n : ℕ} (hf : DependsOn f n) :
    avg f (n + 1) = avg f n := by
  unfold avg
  have hcard :
      (Finset.univ.filter (fun v : Fin (n + 1) → Bool => f (extend v) ≠ 0)).card =
      ((Finset.univ.filter (fun u : Fin n → Bool => f (extend u) ≠ 0)) ×ˢ
        (Finset.univ : Finset Bool)).card := by
    refine Finset.card_bij (fun v _ => splitFin n v) ?_ ?_ ?_
    · intro v hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product, and_true] at hv ⊢
      have heq : f (extend v) = f (extend (fun j : Fin n => v j.castSucc)) :=
        hf _ _ (extend_split v)
      simpa [splitFin, heq] using hv
    · intro v₁ _ v₂ _ h
      exact (splitFin n).injective h
    · intro p hp
      refine ⟨(splitFin n).symm p, ?_, (splitFin n).apply_symm_apply p⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product, and_true] at hp ⊢
      have heq : f (extend ((splitFin n).symm p)) = f (extend p.1) := by
        apply hf
        intro i hi
        have h1 := extend_split ((splitFin n).symm p) i hi
        have h2 : (fun j : Fin n => ((splitFin n).symm p) j.castSucc) = p.1 := by
          funext j
          simp [splitFin]
        rw [h1, h2]
      rw [heq]
      exact hp
  rw [hcard, Finset.card_product, Finset.card_univ, Fintype.card_bool, Nat.cast_mul, Nat.cast_ofNat,
      pow_succ]
  have h2 : (2 : ℝ) ^ n ≠ 0 := by positivity
  field_simp [h2]

private lemma avg_add_right {f : (ℕ → Bool) → ZMod 2} {n : ℕ} (hf : DependsOn f n) (k : ℕ) :
    avg f (n + k) = avg f n := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← Nat.add_assoc, avg_succ (dependsOn_mono (Nat.le_add_right n k) hf), ih]

private lemma avg_eq_of_dependsOn {f : (ℕ → Bool) → ZMod 2} {m n : ℕ}
    (hm : DependsOn f m) (hn : DependsOn f n) : avg f m = avg f n := by
  have h1 : avg f (max m n) = avg f m := by
    have hle : m ≤ max m n := le_max_left m n
    rw [← Nat.add_sub_of_le hle]
    exact avg_add_right hm (max m n - m)
  have h2 : avg f (max m n) = avg f n := by
    have hle : n ≤ max m n := le_max_right m n
    rw [← Nat.add_sub_of_le hle]
    exact avg_add_right hn (max m n - n)
  exact h1.symm.trans h2

private noncomputable def weight (f : DyadicRing) : ℝ :=
  avg (valFun f) (Classical.choose (dyadic_depends f))

private lemma weight_eq (f : DyadicRing) {n : ℕ} (hn : DependsOn (valFun f) n) :
    weight f = avg (valFun f) n :=
  avg_eq_of_dependsOn (Classical.choose_spec (dyadic_depends f)) hn

private lemma weight_zero : weight 0 = 0 := by
  rw [weight_eq 0 (n := 0) (fun _ _ _ => rfl)]
  have h0 : ∀ x, valFun 0 x = 0 := fun _ => rfl
  simp [avg, h0]

private lemma weight_neg (f : DyadicRing) : weight (-f) = weight f := by
  obtain ⟨n, hn⟩ := dyadic_depends f
  have hneg : DependsOn (valFun (-f)) n := fun x y h => by
    change -(valFun f x) = -(valFun f y)
    rw [hn x y h]
  rw [weight_eq (-f) hneg, weight_eq f hn]
  unfold avg
  have hfilt :
      Finset.univ.filter (fun v : Fin n → Bool => valFun (-f) (extend v) ≠ 0) =
      Finset.univ.filter (fun v : Fin n → Bool => valFun f (extend v) ≠ 0) := by
    ext v
    rw [Finset.mem_filter, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and]
    change -(valFun f (extend v)) ≠ 0 ↔ valFun f (extend v) ≠ 0
    exact neg_ne_zero
  rw [hfilt]

private lemma weight_eq_zero_iff (f : DyadicRing) : weight f = 0 ↔ f = 0 := by
  constructor
  · intro hw
    obtain ⟨n, hn⟩ := dyadic_depends f
    rw [weight_eq f hn] at hw
    unfold avg at hw
    have hpos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    have hcard0 :
        ((Finset.univ.filter (fun v : Fin n → Bool => valFun f (extend v) ≠ 0)).card : ℝ) = 0 :=
      (div_eq_zero_iff.mp hw).resolve_right hpos.ne'
    have hcard : (Finset.univ.filter (fun v : Fin n → Bool => valFun f (extend v) ≠ 0)).card = 0 :=
      Nat.cast_eq_zero.mp hcard0
    have hempty := Finset.card_eq_zero.mp hcard
    apply dyadic_ext
    intro x
    let v : Fin n → Bool := fun i => x i.1
    have hv : valFun f (extend v) = 0 := by
      by_contra hne
      have hmem : v ∈ Finset.univ.filter (fun u : Fin n → Bool => valFun f (extend u) ≠ 0) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ v, hne⟩
      rw [hempty] at hmem
      exact Finset.notMem_empty v hmem
    have hx : valFun f x = valFun f (extend v) := by
      apply hn
      intro i hi
      simp [extend, hi, v]
    rw [hx, hv]
    rfl
  · rintro rfl
    exact weight_zero

private lemma weight_add_le (f g : DyadicRing) : weight (f + g) ≤ weight f + weight g := by
  obtain ⟨m, hm⟩ := dyadic_depends f
  obtain ⟨n, hn⟩ := dyadic_depends g
  let N := max m n
  have hmN : DependsOn (valFun f) N := dependsOn_mono (le_max_left m n) hm
  have hnN : DependsOn (valFun g) N := dependsOn_mono (le_max_right m n) hn
  have hfgN : DependsOn (valFun (f + g)) N := fun x y h => by
    change valFun f x + valFun g x = valFun f y + valFun g y
    rw [hmN x y h, hnN x y h]
  rw [weight_eq (f + g) hfgN, weight_eq f hmN, weight_eq g hnN]
  unfold avg
  rw [← add_div]
  gcongr
  have hsub :
      Finset.univ.filter (fun v : Fin N → Bool => valFun (f + g) (extend v) ≠ 0) ⊆
      Finset.univ.filter (fun v : Fin N → Bool => valFun f (extend v) ≠ 0) ∪
      Finset.univ.filter (fun v : Fin N → Bool => valFun g (extend v) ≠ 0) := by
    intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hv ⊢
    by_contra h
    push Not at h
    apply hv
    change valFun f (extend v) + valFun g (extend v) = 0
    rw [h.1, h.2, add_zero]
  have hcard := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  exact_mod_cast hcard

private lemma weight_mul_le_left (f g : DyadicRing) : weight (f * g) ≤ weight f := by
  obtain ⟨m, hm⟩ := dyadic_depends f
  obtain ⟨n, hn⟩ := dyadic_depends g
  let N := max m n
  have hmN : DependsOn (valFun f) N := dependsOn_mono (le_max_left m n) hm
  have hnN : DependsOn (valFun g) N := dependsOn_mono (le_max_right m n) hn
  have hfgN : DependsOn (valFun (f * g)) N := fun x y h => by
    change valFun f x * valFun g x = valFun f y * valFun g y
    rw [hmN x y h, hnN x y h]
  rw [weight_eq (f * g) hfgN, weight_eq f hmN]
  unfold avg
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hsub :
      Finset.univ.filter (fun v : Fin N → Bool => valFun (f * g) (extend v) ≠ 0) ⊆
      Finset.univ.filter (fun v : Fin N → Bool => valFun f (extend v) ≠ 0) := by
    intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
    intro h0
    apply hv
    change valFun f (extend v) * valFun g (extend v) = 0
    rw [h0, zero_mul]
  exact_mod_cast Finset.card_le_card hsub

private lemma weight_mul_le_right (f g : DyadicRing) : weight (f * g) ≤ weight g := by
  rw [mul_comm]
  exact weight_mul_le_left g f

private noncomputable local instance : MetricSpace DyadicRing where
  dist f g := weight (f - g)
  dist_self f := by simp [weight_zero]
  dist_comm f g := by rw [← neg_sub, weight_neg]
  dist_triangle f g h := by
    have hsub : f - h = (f - g) + (g - h) := by ring
    rw [hsub]
    exact weight_add_le (f - g) (g - h)
  eq_of_dist_eq_zero {f g} h := sub_eq_zero.mp ((weight_eq_zero_iff (f - g)).mp h)

private lemma dist_dyadic_def (f g : DyadicRing) : dist f g = weight (f - g) := rfl

private local instance : ContinuousAdd DyadicRing := by
  refine ⟨Metric.continuous_iff.mpr ?_⟩
  intro p ε hε
  refine ⟨ε / 2, half_pos hε, fun q hq => ?_⟩
  have h1 : dist q.1 p.1 < ε / 2 := (le_max_left _ _).trans_lt hq
  have h2 : dist q.2 p.2 < ε / 2 := (le_max_right _ _).trans_lt hq
  rw [dist_dyadic_def] at h1 h2 ⊢
  have hsub : q.1 + q.2 - (p.1 + p.2) = (q.1 - p.1) + (q.2 - p.2) := by ring
  rw [hsub]
  linarith [weight_add_le (q.1 - p.1) (q.2 - p.2)]

private local instance : ContinuousMul DyadicRing := by
  refine ⟨Metric.continuous_iff.mpr ?_⟩
  intro p ε hε
  refine ⟨ε / 2, half_pos hε, fun q hq => ?_⟩
  have h1 : dist q.1 p.1 < ε / 2 := (le_max_left _ _).trans_lt hq
  have h2 : dist q.2 p.2 < ε / 2 := (le_max_right _ _).trans_lt hq
  rw [dist_dyadic_def] at h1 h2 ⊢
  have hsub : q.1 * q.2 - p.1 * p.2 = (q.1 - p.1) * q.2 + p.1 * (q.2 - p.2) := by ring
  rw [hsub]
  have hle1 := weight_add_le ((q.1 - p.1) * q.2) (p.1 * (q.2 - p.2))
  have hle2 := weight_mul_le_left (q.1 - p.1) q.2
  have hle3 := weight_mul_le_right p.1 (q.2 - p.2)
  linarith

private local instance : ContinuousNeg DyadicRing := by
  refine ⟨Metric.continuous_iff.mpr ?_⟩
  intro x ε hε
  refine ⟨ε, hε, fun y hy => ?_⟩
  rw [dist_dyadic_def] at hy ⊢
  have hsub : -y - -x = -(y - x) := by ring
  rw [hsub, weight_neg]
  exact hy

private local instance : IsTopologicalRing DyadicRing where

private def cyl (k : ℕ) (v : Fin k → Bool) : DyadicRing :=
  ⟨fun x => if ∀ i : Fin k, x i.1 = v i then 1 else 0, ⟨k, by
    intro x y h
    have hiff : (∀ i : Fin k, x i.1 = v i) ↔ (∀ i : Fin k, y i.1 = v i) := by
      constructor <;> intro hx i
      · rw [← h i.1 i.2]; exact hx i
      · rw [h i.1 i.2]; exact hx i
    simp [hiff]⟩⟩

private lemma weight_cyl (k : ℕ) (v : Fin k → Bool) :
    weight (cyl k v) = 1 / (2 : ℝ) ^ k := by
  have hdep : DependsOn (valFun (cyl k v)) k := by
    intro x y h
    have hiff : (∀ i : Fin k, x i.1 = v i) ↔ (∀ i : Fin k, y i.1 = v i) := by
      constructor <;> intro hx i
      · rw [← h i.1 i.2]; exact hx i
      · rw [h i.1 i.2]; exact hx i
    simp [valFun, cyl, hiff]
  rw [weight_eq (cyl k v) hdep]
  unfold avg
  have hfilt :
      Finset.univ.filter (fun u : Fin k → Bool => valFun (cyl k v) (extend u) ≠ 0) = {v} := by
    ext u
    rw [Finset.mem_filter, Finset.mem_singleton]
    simp only [Finset.mem_univ, true_and]
    change (if ∀ i : Fin k, extend u i.1 = v i then (1 : ZMod 2) else 0) ≠ 0 ↔ u = v
    have heq : (∀ i : Fin k, extend u i.1 = v i) ↔ u = v := by
      constructor
      · intro h
        funext i
        simpa [extend, i.2] using h i
      · rintro rfl i
        simp [extend, i.2]
    split_ifs with h
    · simp [heq.mp h]
    · simp [mt heq.mpr h]
  rw [hfilt, Finset.card_singleton, Nat.cast_one]

private lemma prod_one_sub_cyl_eq_zero (k : ℕ) :
    (∏ v : Fin k → Bool, (1 - cyl k v)) = 0 := by
  apply dyadic_ext
  intro x
  have hval : ∀ (S : Finset (Fin k → Bool)),
      valFun (∏ v ∈ S, (1 - cyl k v)) x = ∏ v ∈ S, valFun (1 - cyl k v) x := by
    intro S
    induction S using Finset.cons_induction with
    | empty => rfl
    | cons a s ha ih =>
      rw [Finset.prod_cons, Finset.prod_cons]
      change valFun (1 - cyl k a) x * valFun (∏ v ∈ s, (1 - cyl k v)) x = _
      rw [ih]
  rw [hval]
  let v₀ : Fin k → Bool := fun i => x i.1
  refine Finset.prod_eq_zero (Finset.mem_univ v₀) ?_
  change (1 : ZMod 2) - (if ∀ i : Fin k, x i.1 = v₀ i then 1 else 0) = 0
  simp [v₀]

private lemma msystem_finset_prod {M : Set DyadicRing}
    (hM : ∀ x ∈ M, ∀ y ∈ M, ∃ g : DyadicRing, x * g * y ∈ M)
    {ι : Type} (f : ι → DyadicRing) (S : Finset ι) (hS : S.Nonempty)
    (hf : ∀ i ∈ S, f i ∈ M) :
    ∃ h : DyadicRing, h * ∏ i ∈ S, f i ∈ M := by
  revert hf
  induction hS using Finset.Nonempty.cons_induction with
  | singleton a =>
    intro hf
    refine ⟨1, ?_⟩
    simpa using hf a (Finset.mem_singleton_self a)
  | cons a s ha hs ih =>
    intro hf
    obtain ⟨h, hh⟩ := ih (fun i hi => hf i (Finset.mem_cons_of_mem hi))
    have haM : f a ∈ M := hf a (Finset.mem_cons_self a s)
    obtain ⟨g, hg⟩ := hM _ hh _ haM
    refine ⟨h * g, ?_⟩
    rw [Finset.prod_cons]
    have heq : (h * g) * (f a * ∏ i ∈ s, f i) = (h * ∏ i ∈ s, f i) * g * f a := by ring
    rw [heq]
    exact hg

private lemma disproof_core : ¬ (type_of% @OMA.S_mo_288072.main) := by
  intro hmain
  let N : Set DyadicRing := {x | x ≠ 0}
  have hN_open : IsOpen N := isOpen_ne
  have hN_nsys : ∀ x ∈ N, ∃ f : DyadicRing, x * f * x ∈ N := by
    intro x hx
    exact ⟨1, by rwa [dyadic_mul_idem]⟩
  have h1N : (1 : DyadicRing) ∈ N := by
    intro h10
    have h0 := congrArg (fun r => valFun r (fun _ => false)) h10
    change (1 : ZMod 2) = 0 at h0
    exact one_ne_zero h0
  obtain ⟨M, hM_open, hM_msys, h1M, hMN⟩ := hmain DyadicRing N hN_open hN_nsys 1 h1N
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hM_open 1 h1M
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
  have hmem : ∀ v : Fin k → Bool, (1 - cyl k v) ∈ M := by
    intro v
    apply hball
    rw [Metric.mem_ball, dist_dyadic_def]
    have hsub : 1 - cyl k v - 1 = -(cyl k v) := by ring
    rw [hsub, weight_neg, weight_cyl]
    simpa [one_div, inv_pow] using hk
  have huniv : (Finset.univ : Finset (Fin k → Bool)).Nonempty :=
    ⟨fun _ => false, Finset.mem_univ _⟩
  obtain ⟨h, hh⟩ := msystem_finset_prod hM_msys (fun v => 1 - cyl k v) Finset.univ huniv
    (fun v _ => hmem v)
  rw [prod_one_sub_cyl_eq_zero, mul_zero] at hh
  exact hMN hh rfl

end OMA.S_mo_288072.Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_288072.main) :=
  OMA.S_mo_288072.Disproof.disproof_core
