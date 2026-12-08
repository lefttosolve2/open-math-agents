import OMAStatements.S_mo_163210

namespace SplitMod
open Function Set Filter OMA.S_mo_163210
open scoped Topology

abbrev Code := Σ s : Set ℕ, s → ℝ
abbrev G := Set Code
abbrev H (I : Type*) := lp (fun _ : I => ℝ) 2
instance : Infinite Code := Infinite.of_injective (fun n : ℕ => (⟨{n}, fun _ => 0⟩ : Code)) (by intro a b h; have := congrArg Sigma.fst h; simpa using this)
def Fits {I : Type*} (f : I → ℝ) (p : Code) : Prop := ∃ e : p.1 ≃ support f, ∀ j, f (e j) = p.2 j
def Ball {I : Type*} (f : I → ℝ) := ∀ s : Finset I, s.sum f ≤ 1

lemma exists_code {I : Type*} (f : I → ℝ) (h : (support f).Countable) : ∃ p, Fits f p := by
  classical
  obtain ⟨g,hg⟩ := h.exists_injective_nat
  let e := Equiv.ofInjective g hg
  exact ⟨⟨Set.range g, fun j => f (e.symm j)⟩, e.symm, fun _ => rfl⟩

lemma large_fiber (f : G → Code) : ∃ p, ¬ ({j | f j = p} : Set G).Countable := by
  have hc : Cardinal.mk Code < Cardinal.mk G := by rw [Cardinal.mk_set]; exact Cardinal.cantor _
  have : Uncountable G := Cardinal.aleph0_lt_mk_iff.mp ((Cardinal.aleph0_le_mk Code).trans_lt hc)
  obtain ⟨p, hp⟩ := Cardinal.exists_uncountable_fiber f hc
  exact ⟨p, fun h => hp.not_countable h⟩

lemma finite_blocks {I : Type*} (f : G → I → ℝ) (hc : ∀ j, (support (f j)).Countable)
    (hr : ∀ i, {j | f j i ≠ 0}.Countable) : ∃ p : Code, ∀ n : ℕ, ∃ g : Fin n ↪ G,
      (∀ j, Fits (f (g j)) p) ∧ Pairwise (fun j k => Disjoint (support (f (g j))) (support (f (g k)))) := by
  classical
  choose c hc' using fun j => exists_code (f j) (hc j)
  obtain ⟨p,hp⟩ := large_fiber c
  use p
  intro n
  induction n with
  | zero => exact ⟨Function.Embedding.ofIsEmpty, fun j => Fin.elim0 j, fun j => Fin.elim0 j⟩
  | succ n ih =>
    obtain ⟨g,hg,hd⟩ := ih
    let bad := Set.range g ∪ ⋃ k : Fin n, ⋃ i ∈ support (f (g k)), {j | f j i ≠ 0}
    have hb : bad.Countable := (Set.countable_range g).union (Set.countable_iUnion fun k => (hc _).biUnion fun i _ => hr i)
    obtain ⟨j, hj, hj'⟩ := Set.not_subset.mp (fun h => hp (hb.mono h))
    have h1 : j ∉ Set.range g := fun h => hj' (Or.inl h)
    have h2 k : Disjoint (support (f j)) (support (f (g k))) := by
      apply Set.disjoint_left.mpr
      intro i hi hi'
      exact hj' (Or.inr (Set.mem_iUnion.mpr ⟨k, Set.mem_iUnion₂.mpr ⟨i,hi',hi⟩⟩))
    let g' : Fin (n+1) ↪ G := ⟨Fin.cons j g, Fin.cons_injective_iff.mpr ⟨h1,g.injective⟩⟩
    refine ⟨g', ?_, ?_⟩
    · refine Fin.cases ?_ (fun k => hg k)
      exact (hj : c j = p) ▸ hc' j
    · intro a b
      refine Fin.cases ?_ (fun k => ?_) a <;> refine Fin.cases ?_ (fun l => ?_) b
      · exact fun h => (h rfl).elim
      · exact fun _ => h2 _
      · exact fun _ => (h2 _).symm
      · exact fun h => hd (fun e => h (congrArg Fin.succ e))

lemma transfer {A B : Type*} (e : A ↪ B) (f : B → ℝ) (hz : ∀ b ∉ Set.range e, f b = 0) :
    Ball f ↔ Ball (f ∘ e) := by
  classical
  constructor
  · intro h s
    simpa [Function.comp_def] using h (s.map e)
  · intro h s
    let d := s.preimage e e.injective.injOn
    have hd : d.map e ⊆ s := by intro b hb; obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp hb; exact Finset.mem_preimage.mp ha
    rw [← Finset.sum_subset hd]
    · simpa [Function.comp_def] using h d
    · intro i hi hn
      apply hz
      rintro ⟨j,rfl⟩
      exact hn (Finset.mem_map.mpr ⟨j, Finset.mem_preimage.mpr hi,rfl⟩)

lemma rect {J : Type*} (n : ℕ) (v : J → ℝ) (hv : ∀ j, 0 ≤ v j) :
    Ball (fun x : Fin n × J => v x.2) ↔ ∀ s : Finset J, n * s.sum v ≤ 1 := by
  classical
  constructor
  · intro h s
    simpa [Finset.sum_product] using h (Finset.univ ×ˢ s)
  · intro h s
    let t := s.image Prod.snd
    have hs : s ⊆ (Finset.univ : Finset (Fin n)) ×ˢ t := by intro x hx; exact Finset.mem_product.mpr ⟨Finset.mem_univ _,Finset.mem_image_of_mem _ hx⟩
    apply (Finset.sum_le_sum_of_subset_of_nonneg hs (fun j _ _ => hv j.2)).trans
    simpa [Finset.sum_product] using h t

lemma ball_blocks {I : Type*} {p : Code} {n : ℕ} {f : Fin n → I → ℝ} (M : ℝ → ℝ)
    (hz : M 0 = 0) (hnn : ∀ t, 0 ≤ M t) (hf : ∀ j, Fits (f j) p)
    (hd : Pairwise fun j k => Disjoint (support (f j)) (support (f k))) :
    Ball (fun i => M (∑ j, f j i)) ↔ ∀ s : Finset p.1, n * s.sum (fun z => M (p.2 z)) ≤ 1 := by
  classical
  choose e he using hf
  let g (x : Fin n × p.1) : I := (e x.1 x.2).val
  have hin j z : g (j,z) ∈ support (f j) := (e j z).property
  have hg : Injective g := by
    rintro ⟨j,z⟩ ⟨k,w⟩ h
    obtain rfl : j = k := by by_contra h'; exact Set.disjoint_left.mp (hd h') (hin j z) (h.symm ▸ hin k w)
    have hzw : z = w := (e j).injective (Subtype.ext h)
    simp [hzw]
  let emb : Fin n × p.1 ↪ I := ⟨g,hg⟩
  have hn i (h : i ∉ Set.range emb) (j : Fin n) : f j i = 0 := by
    by_contra h'
    let u : support (f j) := ⟨i,h'⟩
    exact h ⟨(j,(e j).symm u), congrArg Subtype.val ((e j).apply_symm_apply u)⟩
  rw [transfer emb _ (fun i h => by simpa [hn i h] using hz)]
  have hv (x : Fin n × p.1) : (∑ j, f j (emb x)) = p.2 x.2 := by
    rw [Finset.sum_eq_single x.1]
    · exact he x.1 x.2
    · intro j _ hj
      by_contra h'
      exact Set.disjoint_left.mp (hd hj) h' (hin x.1 x.2)
    · simp
  simpa [Function.comp_def, hv] using rect n (fun z => M (p.2 z)) (fun _ => hnn _)

lemma countable_row {A : Type*} [DecidableEq A] (L : H A →L[ℝ] ℝ) :
    {j | L (lp.single 2 j (1 : ℝ)) ≠ 0}.Countable := by
  obtain ⟨y,rfl⟩ := (InnerProductSpace.toDual ℝ (H A)).surjective L
  have hy := (lp.summable_inner (𝕜 := ℝ) y y).countable_support
  simpa [Function.support, lp.inner_single_right, real_inner_comm, real_inner_self_eq_norm_sq] using hy

lemma norm_blocks {A : Type*} [DecidableEq A] (n : ℕ) (g : Fin (n^2) ↪ A) :
    ‖(∑ j, lp.single 2 (g j) (1 : ℝ) : H A)‖ = n := by
  classical
  let e (j : Fin (n^2)) : H A := lp.single 2 (g j) 1
  have hi (j k) : inner ℝ (e j) (e k) = if j = k then 1 else 0 := by
    rw [lp.inner_single_left]; simp [e, Pi.single_apply]
  have h : ‖∑ j, e j‖ ^ 2 = (n : ℝ)^2 := by
    rw [← real_inner_self_eq_norm_sq, sum_inner]; simp [inner_sum, hi]
  exact (sq_eq_sq₀ (norm_nonneg _) (Nat.cast_nonneg _)).mp h

lemma profile_obstruction {J : Type*} (v : J → ℝ) (P : ℕ → ℝ → ℝ)
    (hnn : ∀ n x, 0 ≤ P n x) (hsq : ∀ n x, P n x ≤ x^2)
    (good bad : ℕ → ℕ) (hg : ∀ x, Tendsto (fun k => P (good k) x) atTop (𝓝 (x^2)))
    (hb : ∀ x, Tendsto (fun k => P (bad k) x) atTop (𝓝 0))
    (hup : ∀ k (s : Finset J), ∑ j ∈ s, P (good k) (v j) ≤ 1)
    (C : ℝ) (hlo : ∀ k, ∃ s : Finset J, 1 < ∑ j ∈ s, P (bad k) (C*v j)) : False := by
  classical
  have hsum (s : Finset J) : ∑ j ∈ s, (v j)^2 ≤ 1 :=
    le_of_tendsto (tendsto_finsetSum _ (fun j _ => hg (v j))) (Eventually.of_forall (fun k => hup k s))
  have hs : Summable (fun j => (v j)^2) := summable_of_sum_le (fun j => sq_nonneg _) hsum
  have hd : Summable (fun j => (C*v j)^2) := by simpa only [mul_pow] using hs.mul_left (C^2)
  let f (k : ℕ) (j : J) := P (bad k) (C*v j)
  have hnorm (k j) : ‖f k j‖ ≤ (C*v j)^2 := by rw [Real.norm_eq_abs, abs_of_nonneg (hnn _ _)]; exact hsq _ _
  have hl : Tendsto (fun k => ∑' j, f k j) atTop (𝓝 0) := by
    simpa using tendsto_tsum_of_dominated_convergence hd (fun j => hb (C*v j)) (Eventually.of_forall hnorm)
  have ha : (1 : ℝ) ≤ 0 := ge_of_tendsto hl (Eventually.of_forall (fun k => by
    obtain ⟨s,h⟩ := hlo k
    exact h.le.trans ((hd.of_norm_bounded (hnorm k)).sum_le_tsum s (fun j _ => hnn _ _))))
  norm_num at ha

lemma no_copy {I E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (π : I → E →L[ℝ] ℝ) (M : ℝ → ℝ)
    (M0 : M 0 = 0) (Mp : ∀ x, x ≠ 0 → 0 < M x) (M2 : ∀ x, M x ≤ x^2)
    (hball : ∀ x, ‖x‖ ≤ 1 ↔ Ball (fun i => M (π i x)))
    (good bad : ℕ → ℕ) (hgp : ∀ k, 0 < good k) (hbp : ∀ k, 0 < bad k)
    (hg : ∀ x : ℝ, Tendsto (fun k => (good k : ℝ)^2 * M (x/good k)) atTop (𝓝 (x^2)))
    (hb : ∀ x : ℝ, Tendsto (fun k => (bad k : ℝ)^2 * M (x/bad k)) atTop (𝓝 0)) :
    ¬ HasL2Copy ℝ G E := by
  classical
  rintro ⟨T,c,hc,hT⟩
  have Mnn x : 0 ≤ M x := by obtain rfl | h := eq_or_ne x 0; simp [M0]; exact (Mp x h).le
  let e (j : G) : H G := lp.single 2 j 1
  let f (j : G) (i : I) := π i (T (e j))
  have col (j : G) : (support (f j)).Countable := by
    let y := T (e j)
    let z := ‖y‖⁻¹ • y
    have hz : ‖z‖ ≤ 1 := by by_cases h : y = 0 <;> simp [h,z,norm_smul,norm_ne_zero_iff.mpr]
    have hs := (summable_of_sum_le (fun i => Mnn (π i z)) ((hball z).mp hz)).countable_support
    apply hs.mono
    intro i hi
    change M (π i z) ≠ 0
    apply ne_of_gt (Mp _ _)
    simp only [z,map_smul, smul_eq_mul]
    apply mul_ne_zero _ hi
    exact inv_ne_zero (norm_ne_zero_iff.mpr (fun h => hi (by change π i y = 0; simp [h])))
  obtain ⟨p,hp⟩ := finite_blocks f col (fun i => countable_row ((π i).comp T))
  let L := ‖T‖+1
  have hL : 0 < L := by dsimp [L]; positivity
  let P (n : ℕ) (x : ℝ) := (n:ℝ)^2 * M (x/n)
  have htest (n : ℕ) (a : ℝ) (g : Fin (n^2) ↪ G) (hf : ∀ j, Fits (f (g j)) p)
      (hd : Pairwise fun j k => Disjoint (support (f (g j))) (support (f (g k)))) :
      (‖(a/n) • T (∑ j, e (g j))‖ ≤ 1) ↔ ∀ s : Finset p.1, ∑ j ∈ s, P n (a*p.2 j) ≤ 1 := by
    rw [hball]
    convert ball_blocks (fun t => M ((a/n)*t)) (by simp [M0]) (fun t => Mnn _) hf hd using 1
    · simp [f, map_sum, smul_eq_mul]
    · simp [P,Finset.mul_sum,mul_div_assoc,div_mul_eq_mul_div]
  refine profile_obstruction (fun j => L⁻¹*p.2 j) P (fun n x => mul_nonneg (sq_nonneg _) (Mnn _)) ?_ good bad hg hb ?_ (2*L/c) ?_
  · intro n x
    by_cases h : n = 0
    · simp [P,h,sq_nonneg]
    exact (mul_le_mul_of_nonneg_left (M2 _) (sq_nonneg _)).trans_eq (by field_simp)
  · intro k
    let n := good k
    have hn : (0:ℝ) < n := by exact_mod_cast hgp k
    obtain ⟨g,hf,hd⟩ := hp (n^2)
    apply (htest n L⁻¹ g hf hd).mp
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    have ht := T.le_opNorm (∑ j, e (g j))
    rw [show ‖∑ j, e (g j)‖ = n from norm_blocks n g] at ht
    calc _ ≤ (L⁻¹ / n) * (‖T‖ * n) := by gcongr
         _ ≤ 1 := by field_simp; dsimp [L]; linarith
  · intro k
    let n := bad k
    have hn : (0:ℝ) < n := by exact_mod_cast hbp k
    obtain ⟨g,hf,hd⟩ := hp (n^2)
    have ha : ¬ ‖((2/c)/n) • T (∑ j, e (g j))‖ ≤ 1 := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      have ht := hT (∑ j, e (g j))
      rw [show ‖∑ j, e (g j)‖ = n from norm_blocks n g] at ht
      have h := mul_le_mul_of_nonneg_left ht (show 0 ≤ 2 / c / n by positivity)
      field_simp at h ⊢
      nlinarith
    have h := mt (htest n (2/c) g hf hd).mpr ha
    push_neg at h
    simpa only [show ∀ t : ℝ, 2 * L / c * (L⁻¹ * t) = 2 / c * t by intro t; field_simp] using h

abbrev Test (I : Type*) (A : Set ℝ) := Finset I × (I → A)
abbrev W (I : Type*) (A : Set ℝ) := lp (fun _ : Test I A => ℝ) ⊤
section
variable {I : Type*} {A : Set ℝ}
abbrev den (t : Test I A) : ℝ := 1 + ∑ i ∈ t.1, (t.2 i : ℝ)^2
abbrev val (t : Test I A) (f : I → ℝ) (d : ℝ → ℝ → ℝ := (· / ·)) := d (∑ i ∈ t.1, 2*f i*(t.2 i : ℝ)) (den t)
lemma hden (t : Test I A) : 0 < den t := by dsimp [den]; positivity
lemma weight_ball (A : Set ℝ) (M : ℝ → ℝ) (hne : ∀ a ∈ A, -a ∈ A)
    (hma : ∀ x a, a ∈ A → 2*x*a-a^2 ≤ M x) (hat : ∀ x, ∃ a ∈ A, M x = 2*x*a-a^2) (f : I → ℝ) :
    (∀ t : Test I A, |val t f| ≤ 1) ↔ Ball (fun i => M (f i)) := by
  classical
  constructor
  · intro h s
    choose a ha he using hat
    let t : Test I A := (s, fun i => ⟨a (f i),ha _⟩)
    have h' := (le_abs_self (val t f)).trans (h t)
    have h'' := (div_le_one (hden t)).mp h'
    change (∑ i ∈ s, 2 * f i * a (f i)) ≤ 1 + ∑ i ∈ s, (a (f i))^2 at h''
    simp only [he, Finset.sum_sub_distrib]
    linarith
  · intro h t
    rw [val, abs_div, abs_of_pos (hden _), div_le_one (hden _),abs_le]
    have h' (a : I → A) := (Finset.sum_le_sum (s := t.1) (fun i _ => hma (f i) (a i) (a i).property)).trans (h t.1)
    have hp := h' t.2
    have hm := h' (fun i => ⟨-(t.2 i : ℝ), hne _ (t.2 i).property⟩)
    simp [Finset.sum_sub_distrib] at hp hm
    dsimp [den]
    constructor <;> linarith

lemma op_bound (x : H I) (t : Test I A) : ‖val t x‖ ≤ ‖x‖ := by
  classical
  obtain hx | hx := (norm_nonneg x).eq_or_lt
  · have hx' := norm_eq_zero.mp hx.symm
    simp [hx',val]
  let y : H I := ‖x‖⁻¹ • x
  have hy : ‖y‖ = 1 := by simp [y, norm_smul, hx.ne']
  have hunit : Ball fun i => (y i)^2 := by
    intro s
    simpa [Real.norm_eq_abs, sq_abs, hy] using lp.sum_rpow_le_norm_rpow (p := 2) (by norm_num) y s
  have h := (weight_ball (I := I) Set.univ (fun x => x^2) (by simp) (fun x a _ => by nlinarith [sq_nonneg (x-a)]) (fun x => ⟨x,Set.mem_univ _,by ring⟩) y).mpr hunit (t.1, fun i => ⟨(t.2 i : ℝ),Set.mem_univ _⟩)
  change |val t y| ≤ 1 at h
  have he : val t y = ‖x‖⁻¹ * val t x := by
    simp only [val,y,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul, ← mul_div_assoc, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl; intros; ring
  rw [he, abs_mul, abs_of_pos (inv_pos.mpr hx), inv_mul_le_iff₀ hx] at h
  change |val t x| ≤ ‖x‖
  simpa only [mul_one,one_mul] using h

lemma linear_eval {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] (π : I → X →L[ℝ] ℝ) (t : Test I A) :
    ∃ L : X →L[ℝ] ℝ, ∀ y, L y = val t (fun i => π i y) := by
  refine ⟨(den t)⁻¹ • ∑ i ∈ t.1, (2 * (t.2 i : ℝ)) • π i, ?_⟩
  intro y
  simp [val, div_eq_inv_mul, mul_comm, mul_left_comm, mul_assoc]

lemma realise (I : Type) (A : Set ℝ) (M : ℝ → ℝ) (h1 : 1 ∈ A) (hne : ∀ a ∈ A, -a ∈ A)
    (hma : ∀ x a, a ∈ A → 2*x*a-a^2 ≤ M x) (hat : ∀ x, ∃ a ∈ A, M x = 2*x*a-a^2) :
    ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E) (_ : CompleteSpace E)
      (π : I → E →L[ℝ] ℝ) (S : H I →L[ℝ] E), (∀ i x, π i (S x) = x i) ∧
        ∀ x, ‖x‖ ≤ 1 ↔ Ball (fun i => M (π i x)) := by
  classical
  let V := W I A
  let single (i : I) : Test I A := ({i}, fun _ => ⟨1,h1⟩)
  have hsing i f : val (single i) f = f i := by simp [val, den, single]; ring
  let ev (t : Test I A) : V →L[ℝ] ℝ := lp.evalCLM ℝ _ ⊤ t
  choose rhs hrhs using linear_eval (fun i => ev (single i)) (A := A)
  let E := ⨅ t, (ev t - rhs t).ker
  have hE : IsClosed (E : Set V) := by simp only [E, Submodule.coe_iInf]; exact isClosed_iInter (fun t => (ev t - rhs t).isClosed_ker)
  let π (i : I) := (ev (single i)).comp E.subtypeL
  have hy (y : E) (t : Test I A) : (y.val t) = val t (fun i => π i y) := by
    have h := (Submodule.mem_iInf _).mp y.property t
    change ev t y.val - rhs t y.val = 0 at h
    exact (sub_eq_zero.mp h).trans (hrhs t y.val)
  choose L hL using linear_eval (fun i => lp.evalCLM ℝ (fun _ : I => ℝ) 2 i) (A := A)
  have bound (x : H I) t : ‖L t x‖ ≤ ‖x‖ := by rw [hL]; exact op_bound x t
  let F : H I →ₗ[ℝ] V := {
    toFun := fun x => ⟨fun t => L t x, memℓp_infty ⟨‖x‖, by rintro _ ⟨t,rfl⟩; exact bound x t⟩⟩
    map_add' := fun x y => lp.ext (funext (fun t => (L t).map_add x y))
    map_smul' := fun c x => lp.ext (funext (fun t => (L t).map_smul c x)) }
  let T := F.mkContinuous 1 (fun x => (lp.norm_le_of_forall_le (f := F x) (norm_nonneg _) (bound x)).trans_eq (one_mul _).symm)
  have hT (x : H I) t : ev t (T x) = val t x := hL t x
  have hs i x : ev (single i) (T x) = x i := (hT x _).trans (hsing i x)
  let S := T.codRestrict E (fun x => by apply (Submodule.mem_iInf _).mpr; intro t; change ev t (T x) - rhs t (T x) = 0; simp [hrhs,hs,hT])
  refine ⟨E, inferInstance, inferInstance, hE.completeSpace_coe, π, S, hs, fun y => ?_⟩
  rw [← weight_ball A M hne hma hat]
  constructor
  · intro h t
    rw [← hy y t]
    exact (lp.norm_apply_le_norm ENNReal.top_ne_zero y.val t).trans h
  · intro h
    change ‖y.val‖ ≤ 1
    apply lp.norm_le_of_forall_le (by positivity)
    intro t
    change |y.val t| ≤ 1
    rw [hy]; exact h t
end

def edge : ℕ → ℕ
  | 0 => 1
  | n+1 => edge n * (n+2)^2

def mid (n : ℕ) := edge n * (n+2)
lemma epos (n : ℕ) : 0 < edge n := by induction n with | zero => decide | succ n h => simp [edge]; positivity
lemma mpos (n : ℕ) : 0 < mid n := Nat.mul_pos (epos _) (by omega)
lemma emono : Monotone edge := monotone_nat_of_le_succ (fun n => by rw [edge]; exact Nat.le_mul_of_pos_right _ (by positivity))
def Ann (n : ℕ) (x : ℝ) := (edge n : ℝ)*|x| < 1 ∧ 1 < (edge (n+1) : ℝ)*|x|
def A (b : Bool) : Set ℝ := {x | ∀ n, decide (n%2=1) = b → ¬ Ann n x}
lemma separate {n m} {x : ℝ} (h : Ann n x) (h' : Ann m x) : n = m := by
  have aux {n m} (h : Ann n x) (h' : Ann m x) (hn : n < m) : False := by
    have he : (edge (n+1) : ℝ) ≤ edge m := by exact_mod_cast emono hn
    linarith [mul_le_mul_of_nonneg_right he (abs_nonneg x), h.2,h'.1]
  exact le_antisymm (le_of_not_gt (aux h' h)) (le_of_not_gt (aux h h'))
lemma allowed {n x} (h : Ann n x) {b : Bool} (hb : decide (n%2=1) ≠ b) : x ∈ A b := by
  intro m hm h'
  exact hb (separate h h' ▸ hm)
lemma cover (x : ℝ) : x ∈ A false ∨ x ∈ A true := by
  by_cases h : x ∈ A false
  · exact Or.inl h
  · change ¬ ∀ n, decide (n%2=1) = false → ¬ Ann n x at h
    push_neg at h
    obtain ⟨n,hn,hx⟩ := h
    exact Or.inr (allowed hx (by simp [hn]))
lemma closedA (b : Bool) : IsClosed (A b) := by
  simp only [A,Set.setOf_forall]
  apply isClosed_iInter; intro n; apply isClosed_iInter; intro h
  change IsClosed ({x : ℝ | (edge n : ℝ)*|x| < 1} ∩ {x : ℝ | 1 < (edge (n+1) : ℝ)*|x|})ᶜ
  exact ((isOpen_lt (by fun_prop) continuous_const).inter (isOpen_lt continuous_const (by fun_prop))).isClosed_compl
lemma zeroA (b : Bool) : 0 ∈ A b := by simp [A,Ann]
lemma oneA (b : Bool) : 1 ∈ A b := by
  intro n _ hn
  have h := hn.1
  simp [Nat.ne_of_gt (epos n)] at h
lemma negA {b} {x : ℝ} (h : x ∈ A b) : -x ∈ A b := by simpa [A,Ann] using h

def idx (b : Bool) (k : ℕ) := 2*k + b.toNat
lemma idx_col (b : Bool) (k : ℕ) : decide ((idx b k)%2=1) = b := by cases b <;> simp [idx,Nat.add_mod]
lemma idx_grows (b : Bool) : Tendsto (fun k => ((idx b k : ℕ):ℝ)+2) atTop atTop := by
  refine tendsto_atTop_mono (fun n => ?_) tendsto_natCast_atTop_atTop
  exact_mod_cast (show n ≤ idx b n+2 by dsimp [idx]; omega)
lemma eventually_inside (b : Bool) (x : ℝ) : ∀ᶠ k in atTop, x/(mid (idx (!b) k)) ∈ A b := by
  by_cases hx : x = 0
  · simp [hx, zeroA]
  have hx' := abs_pos.mpr hx
  have h := idx_grows (!b)
  filter_upwards [h.eventually_gt_atTop |x|, h.eventually_gt_atTop (1/|x|)] with k h1 h2
  let n := idx (!b) k
  apply allowed (n := n) _ (by simp [n,idx_col])
  change (edge n : ℝ)*|x/mid n| < 1 ∧ 1 < (edge (n+1) : ℝ)*|x/mid n|
  rw [abs_div, Nat.abs_cast]
  have he : (0:ℝ) < edge n := by exact_mod_cast epos n
  have hm : (0:ℝ) < mid n := by exact_mod_cast mpos n
  have h1' : |x| < (n:ℝ)+2 := h1
  have h2' : 1 < ((n:ℝ)+2)*|x| := (div_lt_iff₀ hx').mp h2
  simp only [← mul_div_assoc, div_lt_iff₀ hm, lt_div_iff₀ hm, one_mul]
  simp only [mid, edge, Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_ofNat]
  constructor
  · gcongr
  · nlinarith [mul_lt_mul_of_pos_left h2' (show 0 < (edge n : ℝ)*(n+2) by positivity)]

lemma gap (b : Bool) (k : ℕ) {a : ℝ} (ha : a ∈ A b) :
    (let n := idx b k; |(mid n : ℝ)*a| ≤ 1/((n:ℝ)+2) ∨ (n:ℝ)+2 ≤ |(mid n : ℝ)*a|) := by
  let n := idx b k
  have hh := ha n (idx_col b k)
  change ¬ (_ ∧ _) at hh
  push_neg at hh
  change |(mid n : ℝ)*a| ≤ 1/((n:ℝ)+2) ∨ (n:ℝ)+2 ≤ |(mid n : ℝ)*a|
  rw [abs_mul,Nat.abs_cast]
  by_cases h : (edge n : ℝ)*|a| < 1
  · left
    rw [le_div_iff₀ (by positivity)]
    have h' := hh h
    simp only [edge,Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_ofNat] at h'
    simpa only [mid,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,sq,mul_assoc,mul_comm,mul_left_comm] using h'
  · right
    have h' := mul_le_mul_of_nonneg_right (le_of_not_gt h) (show (0:ℝ) ≤ n+2 by positivity)
    simpa only [mid,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,one_mul,mul_assoc,mul_left_comm,mul_comm] using h'

lemma modular_fn (b : Bool) : ∃ M : ℝ → ℝ,
    (∀ x a, a ∈ A b → 2*x*a-a^2 ≤ M x) ∧ (∀ x, ∃ a ∈ A b, M x = 2*x*a-a^2) ∧
    (∀ x ∈ A b, M x = x^2) ∧ (∀ x, M x ≤ x^2) ∧ (∀ x, x ≠ 0 → 0 < M x) ∧
    (∀ x : ℝ, Tendsto (fun k => (mid (idx (!b) k) : ℝ)^2 * M (x/mid (idx (!b) k))) atTop (𝓝 (x^2))) ∧
    (∀ x : ℝ, Tendsto (fun k => (mid (idx b k) : ℝ)^2 * M (x/mid (idx b k))) atTop (𝓝 0)) := by
  let M (x : ℝ) := x^2 - (Metric.infDist x (A b))^2
  have hu x a (ha : a ∈ A b) : 2*x*a-a^2 ≤ M x := by
    have h := Metric.infDist_le_dist_of_mem (x := x) ha
    rw [Real.dist_eq] at h
    dsimp [M]; nlinarith [pow_le_pow_left₀ Metric.infDist_nonneg h 2, sq_abs (x-a)]
  have hat x : ∃ a ∈ A b, M x = 2*x*a-a^2 := by
    obtain ⟨a,ha,h⟩ := (closedA b).exists_infDist_eq_dist ⟨0,zeroA b⟩ x
    exact ⟨a,ha,by simp [M,h,Real.dist_eq,sq_abs]; ring⟩
  have heq x (hx : x ∈ A b) : M x = x^2 := by simp [M,Metric.infDist_zero_of_mem hx]
  refine ⟨M,hu,hat,heq,fun x => sub_le_self _ (sq_nonneg _),?_,?_,?_⟩
  · intro x hx
    obtain ⟨k,hk⟩ := (eventually_inside b x).exists
    let q := mid (idx (!b) k)
    have hq : (1:ℝ) ≤ q := by exact_mod_cast mpos (idx (!b) k)
    apply lt_of_lt_of_le _ (hu x (x/q) hk)
    have hq' : (0:ℝ) < q := by linarith
    field_simp
    nlinarith [mul_le_mul_of_nonneg_right hq (sq_nonneg x),sq_pos_of_ne_zero hx]
  · intro x
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_inside b x] with k hk
    rw [heq _ hk]; field_simp [Nat.ne_of_gt (mpos _)]
  · intro x
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [(idx_grows b).eventually_gt_atTop (2*|x|), (idx_grows b).eventually_gt_atTop (2*|x|/ε)] with k hk hk'
    let n := idx b k
    let q := mid n
    have hq : (0:ℝ) < q := by exact_mod_cast mpos n
    have hn : (0:ℝ) < (n:ℝ)+2 := by positivity
    obtain ⟨a,ha,he⟩ := hat (x/q)
    change dist ((q:ℝ)^2 * M (x/q)) 0 < ε
    have hnn : 0 ≤ M (x/q) := by simpa using hu (x/q) 0 (zeroA b)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (sq_nonneg _) hnn), he]
    have hform : (q:ℝ)^2*(2*(x/q)*a-a^2) = 2*x*((q:ℝ)*a)-((q:ℝ)*a)^2 := by field_simp
    rw [hform]
    let z : ℝ := (q:ℝ)*a
    have bound : x*z ≤ |x| * |z| := (le_abs_self _).trans_eq (abs_mul _ _)
    change 2*x*z-z^2 < ε
    obtain hs | hl := gap b k ha
    · have h' := mul_le_mul_of_nonneg_left (show |z| ≤ 1/((n:ℝ)+2) from hs) (show 0 ≤ 2*|x| by positivity)
      have h'' := (div_lt_iff₀ hε).mp hk'
      have h : 2*|x|/((n:ℝ)+2) < ε := (div_lt_iff₀ hn).mpr (by dsimp [n]; linarith)
      nlinarith [sq_nonneg z, show 2*|x| * (1/((n:ℝ)+2)) = 2*|x|/((n:ℝ)+2) by ring]
    · have h' : 2*|x| ≤ |z| := (le_of_lt hk).trans hl
      nlinarith [mul_le_mul_of_nonneg_right h' (abs_nonneg z),sq_abs z]

lemma product (I : Type*) (E : Bool → Type*) [∀ i,NormedAddCommGroup (E i)] [∀ i,NormedSpace ℝ (E i)]
    (M : Bool → ℝ → ℝ) (hM : ∀ x, x^2 ≤ M false x + M true x)
    (S : ∀ i, H I →L[ℝ] E i) (hS : ∀ i (x : H I), ‖S i x‖ ≤ 1 → Ball (fun j => M i (x j))) : HasL2Copy ℝ I ((i : Bool) → E i) := by
  let T := ContinuousLinearMap.pi S
  refine ⟨T,1/2,by norm_num,fun x => ?_⟩
  by_contra! ht
  have hx : 0 < ‖x‖ := by linarith [norm_nonneg (T x)]
  let y : H I := (2 / ‖x‖) • x
  have hy : ‖y‖ = 2 := by simp [y,norm_smul,hx.ne']
  have h1 (i : Bool) : ‖S i y‖ ≤ 1 := by
    simp only [y,map_smul,norm_smul,Real.norm_of_nonneg (show 0 ≤ 2/‖x‖ by positivity)]
    have h := norm_le_pi_norm (T x) i
    change ‖S i x‖ ≤ ‖T x‖ at h
    field_simp
    linarith
  have h2 : ‖y‖ ≤ 3/2 := by
    apply lp.norm_le_of_forall_sum_le (by norm_num) (by norm_num)
    intro s
    have h := Finset.sum_le_sum (s := s) (fun j _ => hM (y j))
    rw [Finset.sum_add_distrib] at h
    have hf := hS false y (h1 false) s
    have ht' := hS true y (h1 true) s
    norm_num [Real.norm_eq_abs,sq_abs]; linarith
  linarith

lemma counter : ∃ (E : Bool → Type) (_ : ∀ i, NormedAddCommGroup (E i)) (_ : ∀ i, NormedSpace ℝ (E i))
      (_ : ∀ i, CompleteSpace (E i)), (∀ i, ¬ HasL2Copy ℝ G (E i)) ∧ HasL2Copy ℝ G ((i : Bool) → E i) := by
  classical
  choose M hu hat eqM M2 posM hg hb using modular_fn
  choose E ng ns cs π S hS hball using fun i => realise G (A i) (M i) (oneA i) (fun _ h => negA h) (hu i) (hat i)
  have hnn b x : 0 ≤ M b x := by obtain rfl | h := eq_or_ne x 0; simp [eqM b 0 (zeroA b)]; exact (posM b x h).le
  refine ⟨E,ng,ns,cs,?_,product G E M ?_ S ?_⟩
  · intro i
    exact no_copy (π i) (M i) (by simpa using eqM i 0 (zeroA i)) (posM i) (M2 i) (hball i) _ _ (fun k => mpos _) (fun k => mpos _) (hg i) (hb i)
  · intro x
    obtain h | h := cover x
    · rw [eqM _ _ h]; linarith [hnn true x]
    · rw [eqM _ _ h]; linarith [hnn false x]
  · intro i x hx
    simpa only [hS] using (hball i (S i x)).mp hx

universe u v w z
lemma scalar : ∃ (K : Type u) (_ : RCLike K) (e : K ≃+* ℝ), ∀ t, ‖e t‖ = ‖t‖ := by
  let K := ULift.{u} ℝ
  let e : K ≃+* ℝ := { Equiv.ulift with map_add' := fun _ _ => rfl, map_mul' := fun _ _ => rfl }
  let nf : NormedField K := NormedField.induced K ℝ e e.injective
  let df : DenselyNormedField K := { nf with
    lt_norm_lt := by intro a b ha hab; obtain ⟨x,hx,hx'⟩ := NormedField.exists_lt_norm_lt ℝ ha hab; exact ⟨⟨x⟩, hx,hx'⟩ }
  let alg : Algebra ℝ K := e.symm.toRingHom.toAlgebra
  let na : NormedAlgebra ℝ K := { alg with norm_smul_le := fun r x => by change ‖r * e x‖ ≤ _; exact norm_mul_le _ _ }
  have cs : CompleteSpace K := inferInstanceAs (CompleteSpace (ULift ℝ))
  let rc : RCLike K := {
    df, na, cs with
    star := id
    star_involutive := fun _ => rfl
    star_mul := mul_comm
    star_add := fun _ _ => rfl
    re := e.toAddMonoidHom
    im := 0
    I := 0
    I_re_ax := map_zero _
    I_mul_I_ax := Or.inl rfl
    re_add_im_ax := by intro z; simp; rfl
    ofReal_re_ax := fun _ => rfl
    ofReal_im_ax := fun _ => rfl
    mul_re_ax := by simp
    mul_im_ax := by simp
    conj_re_ax := fun _ => rfl
    conj_im_ax := by simp
    conj_I_ax := by simp
    norm_sq_eq_def_ax := by intro z; change |z.down|^2 = z.down * z.down + 0*0; rw [sq_abs]; ring
    mul_im_I_ax := by simp
    le_iff_re_im := by simp; rfl }
  exact ⟨K,rc,e,fun _ => rfl⟩

abbrev HK (S : Type*) [NormedField S] (J : Type*) := lp (fun _ : J => S) 2
lemma normform {S J : Type*} [RCLike S] (v : HK S J) : ‖v‖^2 = ∑' j, ‖v j‖^2 := by simpa using lp.norm_rpow_eq_tsum (p := 2) (by norm_num) v
lemma pull {K L : Type*} [RCLike K] [RCLike L] {I J : Type*} (d : J ≃ I) (e : K ≃+* L)
    (he : ∀ t, ‖e t‖ = ‖t‖) {E F : Type*} [NormedAddCommGroup E] [NormedSpace L E]
    [NormedAddCommGroup F] [NormedSpace K F] (b : E →+ F) (hb : ∀ c x, b (e c • x) = c • b x)
    (bn : ∀ x, ‖b x‖ = ‖x‖) : HasL2Copy L I E → HasL2Copy K J F := by
  let D (x : HK K J) : HK L I := ⟨fun i => e (x (d.symm i)), by
    apply memℓp_gen
    simp only [he]
    exact d.symm.summable_iff.mpr ((lp.memℓp x).summable (by norm_num))⟩
  have hD x : ‖D x‖ = ‖x‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [normform,normform]
    change (∑' i, ‖e (x (d.symm i))‖^2) = _
    simp only [he]; exact d.symm.tsum_eq (fun j => ‖x j‖^2)
  have hadd x y : D (x+y) = D x + D y := lp.ext (funext (fun i => e.map_add _ _))
  have hsm c x : D (c • x) = e c • D x := lp.ext (funext (fun i => e.map_mul _ _))
  rintro ⟨T,c,hc,hT⟩
  let U : HK K J →ₗ[K] F := { toFun := fun x => b (T (D x)), map_add' := by simp [hadd], map_smul' := by simp [hsm,hb] }
  refine ⟨U.mkContinuous ‖T‖ (fun x => ?_),c,hc,fun x => ?_⟩
  · change ‖b (T (D x))‖ ≤ _; rw [bn,← hD x]; exact T.le_opNorm _
  · change _ ≤ ‖b (T (D x))‖; rw [bn,← hD x]; exact hT _

lemma wide : ∃ (K : Type u) (_ : RCLike K) (J : Type v) (_ : Infinite J)
      (ι : Type w) (_ : Fintype ι) (F : ι → Type z) (_ : ∀ i, NormedAddCommGroup (F i))
      (_ : ∀ i, NormedSpace K (F i)) (_ : ∀ i, CompleteSpace (F i)),
      (∀ i, ¬ HasL2Copy K J (F i)) ∧ HasL2Copy K J ((i : ι) → F i) := by
  classical
  obtain ⟨E,ng,ns0,cs,hno,hyes⟩ := counter
  obtain ⟨K,_,e,he⟩ := scalar.{u}
  let J := ULift.{v} G
  let ι := ULift.{w} Bool
  let F (i : ι) := ULift.{z} (E i.down)
  let modK (i : ι) : Module K (F i) := Module.compHom (F i) e.toRingHom
  let ns (i : ι) : NormedSpace K (F i) := { modK i with norm_smul_le := fun c x => by change ‖e c • x‖ ≤ _; rw [norm_smul,he] }
  refine ⟨K, inferInstance,J,inferInstance,ι,inferInstance,F,inferInstance,ns,inferInstance,?_,?_⟩
  · intro i h
    apply hno i.down
    apply pull Equiv.ulift.symm e.symm (fun c => by simpa using (he (e.symm c)).symm) (AddEquiv.ulift.toAddMonoidHom : F i →+ E i.down) _ (fun _ => rfl) h
    intro c x
    change e (e.symm c) • x.down = c • x.down
    simp
  · let b : ((i : Bool) → E i) →+ ((i : ι) → F i) := { toFun := fun x i => ⟨x i.down⟩, map_zero' := rfl, map_add' := fun _ _ => rfl }
    apply pull Equiv.ulift e he b (fun _ _ => rfl) _ hyes
    intro x
    apply le_antisymm
    · apply (pi_norm_le_iff_of_nonneg (norm_nonneg x)).mpr
      intro i; exact norm_le_pi_norm x i.down
    · apply (pi_norm_le_iff_of_nonneg (norm_nonneg (b x))).mpr
      intro i; exact norm_le_pi_norm (b x) (ULift.up i)
end SplitMod

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_163210.main) := by
  intro h
  apply SplitMod.wide.elim
  rintro K ⟨inst,J,inf,ι,fin,E,ng,ns,cs,hno,hyes⟩
  exact h K J ι E hno hyes