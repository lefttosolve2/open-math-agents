import OMAStatements.S_mo_382201
import Mathlib
-- Credit: @pankajarm

open OMA.S_mo_382201

namespace X188w3C

lemma listSum_eq {V : Type} [AddCommGroup V] (L : List V) : listSum L = L.sum := by
  induction L with
  | nil => rfl
  | cons x xs ih => rw [listSum, ih, List.sum_cons]

lemma lsum_nodup {ι M : Type} [AddCommGroup M] [DecidableEq ι] (L : List ι) (hL : L.Nodup)
    (g : ι → M) : listSum (L.map g) = ∑ i ∈ L.toFinset, g i := by
  rw [listSum_eq, List.sum_toFinset _ hL]

lemma lsum_fin {ι M : Type} [AddCommGroup M] (T : Finset ι) (g : ι → M) :
    listSum (T.toList.map g) = ∑ i ∈ T, g i := by
  rw [listSum_eq, Finset.sum_map_toList]

lemma hfs_iff {ι V : Type} [Zero V] [DecidableEq ι] (f : ι → V) :
    HasFinSupp f ↔ ∃ T : Finset ι, ∀ i, f i ≠ 0 → i ∈ T := by
  constructor
  · rintro ⟨L, -, hL⟩
    exact ⟨L.toFinset, fun i hi => List.mem_toFinset.2 (hL i hi)⟩
  · rintro ⟨T, hT⟩
    exact ⟨T.toList, Finset.nodup_toList T, fun i hi => Finset.mem_toList.2 (hT i hi)⟩

lemma sum_cover {ι M : Type} [AddCommMonoid M] [DecidableEq ι] (g : ι → M) (T T' : Finset ι)
    (hT : ∀ i, g i ≠ 0 → i ∈ T) (hT' : ∀ i, g i ≠ 0 → i ∈ T') :
    ∑ i ∈ T, g i = ∑ i ∈ T', g i := by
  have h1 : ∑ i ∈ T ∩ T', g i = ∑ i ∈ T, g i := by
    apply Finset.sum_subset Finset.inter_subset_left
    intro i hi hni
    by_contra hc
    exact hni (Finset.mem_inter.2 ⟨hi, hT' i hc⟩)
  have h2 : ∑ i ∈ T ∩ T', g i = ∑ i ∈ T', g i := by
    apply Finset.sum_subset Finset.inter_subset_right
    intro i hi hni
    by_contra hc
    exact hni (Finset.mem_inter.2 ⟨hT i hc, hi⟩)
  rw [← h1, h2]

lemma hfs_zero {ι V : Type} [Zero V] : HasFinSupp (fun _ : ι => (0 : V)) :=
  ⟨[], List.nodup_nil, fun i h => absurd rfl h⟩

lemma hfs_add {ι V : Type} [AddCommGroup V] [DecidableEq ι] (f g : ι → V)
    (hf : HasFinSupp f) (hg : HasFinSupp g) : HasFinSupp (fun j => f j + g j) := by
  rw [hfs_iff] at *
  obtain ⟨T, hT⟩ := hf
  obtain ⟨T', hT'⟩ := hg
  refine ⟨T ∪ T', fun i hi => ?_⟩
  by_cases h : f i = 0
  · rw [h, zero_add] at hi; exact Finset.mem_union_right _ (hT' i hi)
  · exact Finset.mem_union_left _ (hT i h)

lemma hfs_smul {k ι V : Type} [CommRing k] [AddCommGroup V] [Module k V] [DecidableEq ι] (c : k)
    (f : ι → V) (hf : HasFinSupp f) : HasFinSupp (fun j => c • f j) := by
  rw [hfs_iff] at *
  obtain ⟨T, hT⟩ := hf
  refine ⟨T, fun i hi => hT i ?_⟩
  intro h; rw [h, smul_zero] at hi; exact hi rfl

lemma hfs_sum {α ι V : Type} [AddCommGroup V] [DecidableEq ι] (S : Finset α) (G : α → ι → V)
    (hG : ∀ a, HasFinSupp (G a)) : HasFinSupp (fun j => ∑ a ∈ S, G a j) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using (hfs_zero : HasFinSupp (fun _ : ι => (0 : V)))
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact hfs_add _ _ (hG a) ih

lemma phi_sum {α ι V W : Type} [AddCommGroup V] [AddCommGroup W] [DecidableEq ι]
    (φ : (ι → V) → (ι → W))
    (hadd : ∀ f g, HasFinSupp f → HasFinSupp g → ∀ i, φ (fun j => f j + g j) i = φ f i + φ g i)
    (S : Finset α) (G : α → ι → V) (hG : ∀ a, HasFinSupp (G a)) (i : ι) :
    φ (fun j => ∑ a ∈ S, G a j) i = ∑ a ∈ S, φ (G a) i := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    have h := hadd (fun _ => 0) (fun _ => 0) hfs_zero hfs_zero i
    simp only [add_zero] at h
    have : φ (fun _ => (0 : V)) i = φ (fun _ => (0 : V)) i + φ (fun _ => (0 : V)) i := h
    exact left_eq_add.mp this
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [hadd _ _ (hG a) (hfs_sum s G hG), ih]

section Hopf

variable {k H ι : Type} [CommRing k] [CommRing H] [Module k H] [DecidableEq ι]
  (A : FreeHopfAlgebra k H ι)

lemma coord_zero (i : ι) : A.coord 0 i = 0 := by
  have := A.coord_add 0 0 i
  simp only [add_zero] at this
  exact left_eq_add.mp this

lemma coord_sum {α : Type} (S : Finset α) (x : α → H) (i : ι) :
    A.coord (∑ a ∈ S, x a) i = ∑ a ∈ S, A.coord (x a) i := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [coord_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, A.coord_add, ih]

include A in
lemma mul_smul' (x : H) (c : k) (y : H) : x * (c • y) = c • (x * y) := by
  rw [mul_comm, A.smul_mul, mul_comm]

lemma cover_exists (h : H) : ∃ T : Finset ι, ∀ i, A.coord h i ≠ 0 → i ∈ T :=
  (hfs_iff _).1 (A.coord_fin h)

lemma basis_sum (h : H) (T : Finset ι) (hT : ∀ i, A.coord h i ≠ 0 → i ∈ T) :
    ∑ i ∈ T, A.coord h i • A.e i = h := by
  rw [← lsum_fin]
  exact A.basis_repr h T.toList (Finset.nodup_toList T) (fun i hi => Finset.mem_toList.2 (hT i hi))

lemma map_fsum {α M N : Type} [AddCommGroup M] [AddCommGroup N] (Λ : M → N)
    (hadd : ∀ x y, Λ (x + y) = Λ x + Λ y) (S : Finset α) (x : α → M) :
    Λ (∑ a ∈ S, x a) = ∑ a ∈ S, Λ (x a) :=
  map_sum (AddMonoidHom.mk' Λ hadd) x S

/-- expand a linear functional along the basis -/
lemma expand {M : Type} [AddCommGroup M] [Module k M] (Λ : H → M)
    (hadd : ∀ x y, Λ (x + y) = Λ x + Λ y) (hsmul : ∀ (c : k) x, Λ (c • x) = c • Λ x)
    (h : H) (T : Finset ι) (hT : ∀ i, A.coord h i ≠ 0 → i ∈ T) :
    ∑ p ∈ T, A.coord h p • Λ (A.e p) = Λ h := by
  conv_rhs => rw [← basis_sum A h T hT]
  rw [map_fsum Λ hadd]
  simp only [hsmul]

lemma comul_cover (h : H) : ∃ T : Finset ι, ∀ i, A.comul h i ≠ 0 → i ∈ T :=
  (hfs_iff _).1 (A.comul_fin h)

lemma antipode_left' (h : H) (T : Finset ι) (hT : ∀ i, A.comul h i ≠ 0 → i ∈ T) :
    ∑ i ∈ T, A.antipode (A.comul h i) * A.e i = A.counit h • (1 : H) := by
  rw [← lsum_fin]
  exact A.antipode_left h T.toList (Finset.nodup_toList T) (fun i hi => Finset.mem_toList.2 (hT i hi))

lemma antipode_right' (h : H) (T : Finset ι) (hT : ∀ i, A.comul h i ≠ 0 → i ∈ T) :
    ∑ i ∈ T, A.comul h i * A.antipode (A.e i) = A.counit h • (1 : H) := by
  rw [← lsum_fin]
  exact A.antipode_right h T.toList (Finset.nodup_toList T) (fun i hi => Finset.mem_toList.2 (hT i hi))

lemma antipode_zero : A.antipode 0 = 0 := by
  have := A.antipode_add 0 0
  simp only [add_zero] at this
  exact left_eq_add.mp this


variable {V : Type} [AddCommGroup V] [Module k V]

/-- right action of `h` on `F ∈ V ⊗ H` -/
noncomputable def ract (F : ι → V) (h : H) (j : ι) : V :=
  ∑ᶠ l, A.coord (A.e l * h) j • F l

lemma ract_eq (F : ι → V) (h : H) (T : Finset ι) (hT : ∀ l, F l ≠ 0 → l ∈ T) (j : ι) :
    ract A F h j = ∑ l ∈ T, A.coord (A.e l * h) j • F l := by
  unfold ract
  apply finsum_eq_sum_of_support_subset
  intro l hl
  simp only [Function.mem_support] at hl
  simp only [Finset.mem_coe]
  apply hT
  intro h0; rw [h0, smul_zero] at hl; exact hl rfl

lemma rAW_eq (L : List ι) (hL : L.Nodup) (F : ι → V) (hF : ∀ i, F i ≠ 0 → i ∈ L) (h : H)
    (j : ι) : rightActWith A L F h j = ract A F h j := by
  rw [rightActWith, lsum_nodup L hL, ract_eq A F h L.toFinset
    (fun i hi => List.mem_toFinset.2 (hF i hi))]

lemma ract_fin (F : ι → V) (hF : HasFinSupp F) (h : H) : HasFinSupp (ract A F h) := by
  obtain ⟨T, hT⟩ := (hfs_iff F).1 hF
  choose U hU using fun l => cover_exists A (A.e l * h)
  rw [hfs_iff]
  refine ⟨T.biUnion U, fun j hj => ?_⟩
  rw [ract_eq A F h T hT] at hj
  obtain ⟨l, hl, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hj
  rw [Finset.mem_biUnion]
  refine ⟨l, hl, hU l j ?_⟩
  intro h0; rw [h0, zero_smul] at hne; exact hne rfl

lemma ract_zero (h : H) (j : ι) : ract A (fun _ => (0 : V)) h j = 0 := by
  rw [ract_eq A _ h ∅ (fun l hl => absurd rfl hl)]; simp

lemma ract_sumF {α : Type} (S : Finset α) (G : α → ι → V) (hG : ∀ a, HasFinSupp (G a))
    (h : H) (j : ι) : ract A (fun l => ∑ a ∈ S, G a l) h j = ∑ a ∈ S, ract A (G a) h j := by
  choose T hT using fun a => (hfs_iff (G a)).1 (hG a)
  have hc : ∀ l, (∑ a ∈ S, G a l) ≠ 0 → l ∈ S.biUnion T := by
    intro l hl
    obtain ⟨a, ha, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hl
    exact Finset.mem_biUnion.2 ⟨a, ha, hT a l hne⟩
  rw [ract_eq A _ h _ hc]
  have : ∀ a ∈ S, ract A (G a) h j = ∑ l ∈ S.biUnion T, A.coord (A.e l * h) j • G a l := by
    intro a ha
    rw [ract_eq A _ h (S.biUnion T)]
    intro l hl
    exact Finset.mem_biUnion.2 ⟨a, ha, hT a l hl⟩
  rw [Finset.sum_congr rfl this, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro l _
  rw [Finset.smul_sum]

lemma ract_addF (F G : ι → V) (hF : HasFinSupp F) (hG : HasFinSupp G) (h : H) (j : ι) :
    ract A (fun l => F l + G l) h j = ract A F h j + ract A G h j := by
  have := ract_sumF A (Finset.univ : Finset Bool) (fun b => if b then F else G)
    (fun b => by cases b <;> simpa) h j
  simpa [add_comm] using this

lemma ract_smulF (c : k) (F : ι → V) (hF : HasFinSupp F) (h : H) (j : ι) :
    ract A (fun l => c • F l) h j = c • ract A F h j := by
  obtain ⟨T, hT⟩ := (hfs_iff F).1 hF
  rw [ract_eq A F h T hT, ract_eq A _ h T, Finset.smul_sum]
  · apply Finset.sum_congr rfl; intro l _; rw [smul_comm]
  · intro l hl; apply hT; intro h0; rw [h0, smul_zero] at hl; exact hl rfl

lemma ract_mapF {W : Type} [AddCommGroup W] [Module k W] (f : V → W)
    (hadd : ∀ x y, f (x + y) = f x + f y) (hsm : ∀ (c : k) x, f (c • x) = c • f x)
    (F : ι → V) (hF : HasFinSupp F) (h : H) (j : ι) :
    ract A (fun l => f (F l)) h j = f (ract A F h j) := by
  have f0 : f 0 = 0 := by
    have := hadd 0 0; simp only [add_zero] at this; exact left_eq_add.mp this
  obtain ⟨T, hT⟩ := (hfs_iff F).1 hF
  rw [ract_eq A F h T hT, ract_eq A _ h T, map_fsum f hadd]
  · simp only [hsm]
  · intro l hl; apply hT; intro h0; rw [h0, f0] at hl; exact hl rfl

/-- linearity in `h` -/
lemma ract_expand (F : ι → V) (hF : HasFinSupp F) (x : H) (T : Finset ι)
    (hT : ∀ i, A.coord x i ≠ 0 → i ∈ T) (j : ι) :
    ∑ p ∈ T, A.coord x p • ract A F (A.e p) j = ract A F x j := by
  obtain ⟨S, hS⟩ := (hfs_iff F).1 hF
  apply expand A (fun y => ract A F y j) _ _ x T hT
  · intro y z
    simp only [ract_eq A F _ S hS, mul_add, A.coord_add, add_smul, Finset.sum_add_distrib]
  · intro c y
    simp only [ract_eq A F _ S hS, mul_smul' A, A.coord_smul, Finset.smul_sum, mul_smul]

lemma ract_assoc (F : ι → V) (hF : HasFinSupp F) (a b : H) (j : ι) :
    ract A (ract A F a) b j = ract A F (a * b) j := by
  obtain ⟨T, hT⟩ := (hfs_iff F).1 hF
  choose U hU using fun l => cover_exists A (A.e l * a)
  have hc : ∀ q, ract A F a q ≠ 0 → q ∈ T.biUnion U := by
    intro q hq
    rw [ract_eq A F a T hT] at hq
    obtain ⟨l, hl, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hq
    refine Finset.mem_biUnion.2 ⟨l, hl, hU l q ?_⟩
    intro h0; rw [h0, zero_smul] at hne; exact hne rfl
  rw [ract_eq A _ b _ hc, ract_eq A F _ T hT]
  simp only [ract_eq A F a T hT, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro l hl
  rw [← Finset.sum_smul]
  congr 1
  have := expand A (fun y => A.coord (y * b) j) (fun x y => by rw [add_mul, A.coord_add])
    (fun c x => by rw [A.smul_mul, A.coord_smul, smul_eq_mul]) (A.e l * a) (T.biUnion U)
    (fun i hi => Finset.mem_biUnion.2 ⟨l, hl, hU l i hi⟩)
  simp only [smul_eq_mul] at this
  rw [mul_assoc] at this
  rw [← this]
  apply Finset.sum_congr rfl
  intro q _
  ring

lemma ract_one (F : ι → V) (hF : HasFinSupp F) (j : ι) : ract A F 1 j = F j := by
  obtain ⟨T, hT⟩ := (hfs_iff F).1 hF
  rw [ract_eq A F 1 T hT]
  simp only [mul_one, A.coord_e, ite_smul, one_smul, zero_smul]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · by_contra hc; exact h (hT j (Ne.symm hc))

lemma tensorOne_fin (v : V) : HasFinSupp (tensorOne A v) := by
  obtain ⟨T, hT⟩ := cover_exists A (1 : H)
  rw [hfs_iff]
  refine ⟨T, fun i hi => hT i ?_⟩
  intro h0; simp only [tensorOne, h0, zero_smul] at hi; exact hi rfl

lemma tensorOne_ract (v : V) (h : H) (j : ι) : ract A (tensorOne A v) h j = A.coord h j • v := by
  obtain ⟨T, hT⟩ := cover_exists A (1 : H)
  have hc : ∀ i, tensorOne A v i ≠ 0 → i ∈ T := by
    intro i hi; apply hT i; intro h0; simp only [tensorOne, h0, zero_smul] at hi; exact hi rfl
  rw [ract_eq A _ h T hc]
  simp only [tensorOne, smul_smul]
  rw [← Finset.sum_smul]
  congr 1
  have := expand A (fun y => A.coord (y * h) j) (fun x y => by rw [add_mul, A.coord_add])
    (fun c x => by rw [A.smul_mul, A.coord_smul, smul_eq_mul]) 1 T hT
  simp only [smul_eq_mul, one_mul] at this
  rw [← this]
  apply Finset.sum_congr rfl
  intro q _
  ring

/-- decomposition `f = ∑ (f i ⊗ 1) e_i` -/
lemma decomp (f : ι → V) (T : Finset ι) (hT : ∀ i, f i ≠ 0 → i ∈ T) (j : ι) :
    f j = ∑ i ∈ T, ract A (tensorOne A (f i)) (A.e i) j := by
  simp only [tensorOne_ract, A.coord_e, ite_smul, one_smul, zero_smul]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · by_contra hc; exact h (hT j hc)


lemma ract_cover (F : ι → V) (T : Finset ι) (hT : ∀ l, F l ≠ 0 → l ∈ T) (h : H)
    (U : ι → Finset ι) (hU : ∀ l i, A.coord (A.e l * h) i ≠ 0 → i ∈ U l) :
    ∀ q, ract A F h q ≠ 0 → q ∈ T.biUnion U := by
  intro q hq
  rw [ract_eq A F h T hT] at hq
  obtain ⟨l, hl, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hq
  refine Finset.mem_biUnion.2 ⟨l, hl, hU l q ?_⟩
  intro h0; rw [h0, zero_smul] at hne; exact hne rfl

lemma rl_ract (φ : (ι → V) → (ι → V)) (hφ : IsRightHLinear A φ)
    (hfin : ∀ f, HasFinSupp f → HasFinSupp (φ f)) (F : ι → V) (hF : HasFinSupp F) (h : H)
    (j : ι) : φ (ract A F h) j = ract A (φ F) h j := by
  obtain ⟨L, hL, hFL⟩ := hF
  obtain ⟨L', hL', hFL'⟩ := hfin F ⟨L, hL, hFL⟩
  have e1 : ract A F h = rightActWith A L F h := funext fun j => (rAW_eq A L hL F hFL h j).symm
  rw [e1, hφ.2.2 F L L' hL hFL hL' hFL' h j, rAW_eq A L' hL' _ hFL']

lemma rl_decomp (φ : (ι → V) → (ι → V)) (hφ : IsRightHLinear A φ)
    (hfin : ∀ f, HasFinSupp f → HasFinSupp (φ f)) (f : ι → V)
    (T : Finset ι) (hT : ∀ i, f i ≠ 0 → i ∈ T) (j : ι) :
    φ f j = ∑ i ∈ T, ract A (φ (tensorOne A (f i))) (A.e i) j := by
  have hf' : f = fun j => ∑ i ∈ T, ract A (tensorOne A (f i)) (A.e i) j :=
    funext (decomp A f T hT)
  conv_lhs => rw [hf']
  rw [phi_sum φ hφ.1 T _ (fun i => ract_fin A _ (tensorOne_fin A _) _)]
  apply Finset.sum_congr rfl
  intro i _
  exact rl_ract A φ hφ hfin _ (tensorOne_fin A _) _ j

/-- good maps `V → V ⊗ H` -/
def Good (ψ : V → ι → V) : Prop :=
  (∀ v w i, ψ (v + w) i = ψ v i + ψ w i) ∧ (∀ (c : k) v i, ψ (c • v) i = c • ψ v i) ∧
    (∀ v, HasFinSupp (ψ v))

omit [DecidableEq ι] in
lemma good_zero (ψ : V → ι → V) (hψ : (∀ v w i, ψ (v + w) i = ψ v i + ψ w i)) :
    ψ 0 = fun _ => 0 := by
  funext i
  have := hψ 0 0 i
  simp only [add_zero] at this
  exact left_eq_add.mp this

noncomputable def Phi (ψ : V → ι → V) (f : ι → V) (j : ι) : V :=
  ∑ᶠ i, ract A (ψ (f i)) (A.e i) j

lemma Phi_eq (ψ : V → ι → V) (hψ : Good (k := k) ψ) (f : ι → V) (T : Finset ι)
    (hT : ∀ i, f i ≠ 0 → i ∈ T) (j : ι) :
    Phi A ψ f j = ∑ i ∈ T, ract A (ψ (f i)) (A.e i) j := by
  unfold Phi
  apply finsum_eq_sum_of_support_subset
  intro i hi
  simp only [Function.mem_support] at hi
  simp only [Finset.mem_coe]
  apply hT
  intro h0
  rw [h0, good_zero ψ hψ.1, ract_zero] at hi
  exact hi rfl

lemma Phi_fin (ψ : V → ι → V) (hψ : Good (k := k) ψ) (f : ι → V) (hf : HasFinSupp f) :
    HasFinSupp (Phi A ψ f) := by
  obtain ⟨T, hT⟩ := (hfs_iff f).1 hf
  have : Phi A ψ f = fun j => ∑ i ∈ T, ract A (ψ (f i)) (A.e i) j :=
    funext (Phi_eq A ψ hψ f T hT)
  rw [this]
  exact hfs_sum T _ (fun i => ract_fin A _ (hψ.2.2 _) _)

lemma Phi_add (ψ : V → ι → V) (hψ : Good (k := k) ψ) (f g : ι → V) (hf : HasFinSupp f)
    (hg : HasFinSupp g) (j : ι) :
    Phi A ψ (fun i => f i + g i) j = Phi A ψ f j + Phi A ψ g j := by
  obtain ⟨T, hT⟩ := (hfs_iff f).1 hf
  obtain ⟨T', hT'⟩ := (hfs_iff g).1 hg
  have c1 : ∀ i, f i ≠ 0 → i ∈ T ∪ T' := fun i hi => Finset.mem_union_left _ (hT i hi)
  have c2 : ∀ i, g i ≠ 0 → i ∈ T ∪ T' := fun i hi => Finset.mem_union_right _ (hT' i hi)
  have c3 : ∀ i, f i + g i ≠ 0 → i ∈ T ∪ T' := by
    intro i hi
    by_cases h : f i = 0
    · rw [h, zero_add] at hi; exact c2 i hi
    · exact c1 i h
  rw [Phi_eq A ψ hψ _ _ c3, Phi_eq A ψ hψ _ _ c1, Phi_eq A ψ hψ _ _ c2, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have : ψ (f i + g i) = fun j => ψ (f i) j + ψ (g i) j := funext (hψ.1 _ _)
  rw [this, ract_addF A _ _ (hψ.2.2 _) (hψ.2.2 _)]

lemma Phi_smul (ψ : V → ι → V) (hψ : Good (k := k) ψ) (c : k) (f : ι → V) (hf : HasFinSupp f)
    (j : ι) : Phi A ψ (fun i => c • f i) j = c • Phi A ψ f j := by
  obtain ⟨T, hT⟩ := (hfs_iff f).1 hf
  have c3 : ∀ i, c • f i ≠ 0 → i ∈ T := by
    intro i hi; apply hT; intro h0; rw [h0, smul_zero] at hi; exact hi rfl
  rw [Phi_eq A ψ hψ _ _ c3, Phi_eq A ψ hψ _ _ hT, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have : ψ (c • f i) = fun j => c • ψ (f i) j := funext (hψ.2.1 _ _)
  rw [this, ract_smulF A _ _ (hψ.2.2 _)]

lemma Phi_ract (ψ : V → ι → V) (hψ : Good (k := k) ψ) (f : ι → V) (hf : HasFinSupp f) (h : H)
    (j : ι) : Phi A ψ (ract A f h) j = ract A (Phi A ψ f) h j := by
  obtain ⟨T, hT⟩ := (hfs_iff f).1 hf
  choose U hU using fun l => cover_exists A (A.e l * h)
  have hQ := ract_cover A f T hT h U hU
  rw [Phi_eq A ψ hψ _ _ hQ]
  have hpsi : ∀ q, ψ (ract A f h q) =
      fun j' => ∑ i ∈ T, A.coord (A.e i * h) q • ψ (f i) j' := by
    intro q
    funext j'
    rw [ract_eq A f h T hT]
    have hadd : ∀ x y, (fun v => ψ v j') (x + y) = (fun v => ψ v j') x + (fun v => ψ v j') y :=
      fun x y => hψ.1 x y j'
    rw [map_fsum (fun v => ψ v j') hadd]
    simp only [hψ.2.1]
  simp only [hpsi]
  have step : ∀ q, ract A (fun j' => ∑ i ∈ T, A.coord (A.e i * h) q • ψ (f i) j') (A.e q) j =
      ∑ i ∈ T, A.coord (A.e i * h) q • ract A (ψ (f i)) (A.e q) j := by
    intro q
    rw [ract_sumF A T _ (fun i => hfs_smul _ _ (hψ.2.2 _))]
    apply Finset.sum_congr rfl
    intro i _
    rw [ract_smulF A _ _ (hψ.2.2 _)]
  simp only [step]
  rw [Finset.sum_comm]
  have hPf : Phi A ψ f = fun j => ∑ i ∈ T, ract A (ψ (f i)) (A.e i) j :=
    funext (Phi_eq A ψ hψ f T hT)
  rw [hPf, ract_sumF A T _ (fun i => ract_fin A _ (hψ.2.2 _) _)]
  apply Finset.sum_congr rfl
  intro i hi
  rw [ract_assoc A _ (hψ.2.2 _)]
  exact ract_expand A _ (hψ.2.2 _) _ _ (fun q hq => Finset.mem_biUnion.2 ⟨i, hi, hU i q hq⟩) j

lemma Phi_tensorOne (ψ : V → ι → V) (hψ : Good (k := k) ψ) (v : V) (j : ι) :
    Phi A ψ (tensorOne A v) j = ψ v j := by
  obtain ⟨T, hT⟩ := cover_exists A (1 : H)
  have hc : ∀ i, tensorOne A v i ≠ 0 → i ∈ T := by
    intro i hi; apply hT i; intro h0; simp only [tensorOne, h0, zero_smul] at hi; exact hi rfl
  rw [Phi_eq A ψ hψ _ _ hc]
  simp only [tensorOne]
  have : ∀ i, ψ (A.coord 1 i • v) = fun j => A.coord 1 i • ψ v j := fun i => funext (hψ.2.1 _ _)
  simp only [this]
  simp only [ract_smulF A _ _ (hψ.2.2 _)]
  rw [ract_expand A _ (hψ.2.2 _) 1 T hT, ract_one A _ (hψ.2.2 _)]

lemma Phi_rl (ψ : V → ι → V) (hψ : Good (k := k) ψ) : IsRightHLinear A (Phi A ψ) := by
  refine ⟨fun f g hf hg i => Phi_add A ψ hψ f g hf hg i,
    fun c f hf i => Phi_smul A ψ hψ c f hf i, ?_⟩
  intro f L L' hL hfL hL' hfL' h j
  have e1 : rightActWith A L f h = ract A f h := funext fun j => rAW_eq A L hL f hfL h j
  rw [e1, rAW_eq A L' hL' _ hfL', Phi_ract A ψ hψ f ⟨L, hL, hfL⟩]

lemma Phi_comp (ψ χ : V → ι → V) (hψ : Good (k := k) ψ) (hχ : Good (k := k) χ)
    (hK : ∀ v, Phi A ψ (χ v) = tensorOne A v) (f : ι → V) (hf : HasFinSupp f) :
    Phi A ψ (Phi A χ f) = f := by
  obtain ⟨T, hT⟩ := (hfs_iff f).1 hf
  funext j
  have hPf : Phi A χ f = fun j => ∑ i ∈ T, ract A (χ (f i)) (A.e i) j :=
    funext (Phi_eq A χ hχ f T hT)
  rw [hPf, phi_sum (Phi A ψ) (fun f g hf hg i => Phi_add A ψ hψ f g hf hg i) T _
    (fun i => ract_fin A _ (hχ.2.2 _) _), decomp A f T hT j]
  apply Finset.sum_congr rfl
  intro i _
  rw [Phi_ract A ψ hψ _ (hχ.2.2 _), hK]


lemma tens_fin (x : H) (v : V) : HasFinSupp (fun q => A.coord x q • v) := by
  obtain ⟨T, hT⟩ := cover_exists A x
  rw [hfs_iff]
  refine ⟨T, fun i hi => hT i ?_⟩
  intro h0; simp only [h0, zero_smul] at hi; exact hi rfl

lemma tens_ract (x : H) (v : V) (h : H) (j : ι) :
    ract A (fun q => A.coord x q • v) h j = A.coord (x * h) j • v := by
  obtain ⟨T, hT⟩ := cover_exists A x
  have hc : ∀ i, A.coord x i • v ≠ 0 → i ∈ T := by
    intro i hi; apply hT i; intro h0; simp only [h0, zero_smul] at hi; exact hi rfl
  rw [ract_eq A _ h T hc]
  simp only [smul_smul]
  rw [← Finset.sum_smul]
  congr 1
  have := expand A (fun y => A.coord (y * h) j) (fun x y => by rw [add_mul, A.coord_add])
    (fun c x => by rw [A.smul_mul, A.coord_smul, smul_eq_mul]) x T hT
  simp only [smul_eq_mul] at this
  rw [← this]
  apply Finset.sum_congr rfl
  intro q _
  ring

section Comod

variable (C : ComoduleStr A V)

lemma good_coact : Good (k := k) C.coact := ⟨C.coact_add, C.coact_smul, C.coact_fin⟩

lemma coact_cover (v : V) : ∃ T : Finset ι, ∀ i, C.coact v i ≠ 0 → i ∈ T :=
  (hfs_iff _).1 (C.coact_fin v)

lemma counit' (v : V) (T : Finset ι) (hT : ∀ i, C.coact v i ≠ 0 → i ∈ T) :
    ∑ i ∈ T, A.counit (A.e i) • C.coact v i = v := by
  rw [← lsum_fin]
  exact C.coact_counit v T.toList (Finset.nodup_toList T) (fun i hi => Finset.mem_toList.2 (hT i hi))

lemma coassoc' (v : V) (T : Finset ι) (hT : ∀ i, C.coact v i ≠ 0 → i ∈ T) (j l : ι) :
    C.coact (C.coact v l) j = ∑ i ∈ T, A.coord (A.comul (A.e i) l) j • C.coact v i := by
  rw [← lsum_fin]
  exact C.coact_coassoc v T.toList (Finset.nodup_toList T)
    (fun i hi => Finset.mem_toList.2 (hT i hi)) j l

noncomputable def rhoP (v : V) (q : ι) : V :=
  ∑ᶠ l, A.coord (A.antipode (A.e l)) q • C.coact v l

lemma rhoP_eq (v : V) (T : Finset ι) (hT : ∀ i, C.coact v i ≠ 0 → i ∈ T) (q : ι) :
    rhoP A C v q = ∑ l ∈ T, A.coord (A.antipode (A.e l)) q • C.coact v l := by
  unfold rhoP
  apply finsum_eq_sum_of_support_subset
  intro l hl
  simp only [Function.mem_support] at hl
  simp only [Finset.mem_coe]
  apply hT
  intro h0; rw [h0, smul_zero] at hl; exact hl rfl

lemma good_rhoP : Good (k := k) (rhoP A C) := by
  refine ⟨?_, ?_, ?_⟩
  · intro v w q
    obtain ⟨T, hT⟩ := coact_cover A C v
    obtain ⟨T', hT'⟩ := coact_cover A C w
    have c1 : ∀ i, C.coact v i ≠ 0 → i ∈ T ∪ T' := fun i hi => Finset.mem_union_left _ (hT i hi)
    have c2 : ∀ i, C.coact w i ≠ 0 → i ∈ T ∪ T' := fun i hi => Finset.mem_union_right _ (hT' i hi)
    have c3 : ∀ i, C.coact (v + w) i ≠ 0 → i ∈ T ∪ T' := by
      intro i hi
      rw [C.coact_add] at hi
      by_cases h : C.coact v i = 0
      · rw [h, zero_add] at hi; exact c2 i hi
      · exact c1 i h
    rw [rhoP_eq A C _ _ c3, rhoP_eq A C _ _ c1, rhoP_eq A C _ _ c2, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [C.coact_add, smul_add]
  · intro c v q
    obtain ⟨T, hT⟩ := coact_cover A C v
    have c3 : ∀ i, C.coact (c • v) i ≠ 0 → i ∈ T := by
      intro i hi; apply hT; intro h0; rw [C.coact_smul, h0, smul_zero] at hi; exact hi rfl
    rw [rhoP_eq A C _ _ c3, rhoP_eq A C _ _ hT, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [C.coact_smul, smul_comm]
  · intro v
    obtain ⟨T, hT⟩ := coact_cover A C v
    have : rhoP A C v = fun q => ∑ l ∈ T, A.coord (A.antipode (A.e l)) q • C.coact v l :=
      funext (rhoP_eq A C v T hT)
    rw [this]
    exact hfs_sum T _ (fun l => tens_fin A _ _)

lemma K1 (v : V) : Phi A (rhoP A C) (C.coact v) = tensorOne A v := by
  funext j
  obtain ⟨L, hL⟩ := coact_cover A C v
  choose Pc hPc using fun (il : ι × ι) => cover_exists A (A.comul (A.e il.1) il.2)
  choose Cc hCc using fun i => comul_cover A (A.e i)
  set Lb := L ∪ L.biUnion Cc
  have hLb : ∀ i, C.coact v i ≠ 0 → i ∈ Lb := fun i hi => Finset.mem_union_left _ (hL i hi)
  rw [Phi_eq A _ (good_rhoP A C) _ Lb hLb]
  -- inner computation
  have inner : ∀ l, ract A (rhoP A C (C.coact v l)) (A.e l) j =
      ∑ i ∈ L, A.coord (A.antipode (A.comul (A.e i) l) * A.e l) j • C.coact v i := by
    intro l
    set P := L.biUnion (fun i => Pc (i, l))
    have hP : ∀ p, C.coact (C.coact v l) p ≠ 0 → p ∈ P := by
      intro p hp
      rw [coassoc' A C v L hL] at hp
      obtain ⟨i, hi, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hp
      refine Finset.mem_biUnion.2 ⟨i, hi, hPc (i, l) p ?_⟩
      intro h0; rw [h0, zero_smul] at hne; exact hne rfl
    have e1 : rhoP A C (C.coact v l) = fun q => ∑ p ∈ P,
        A.coord (A.antipode (A.e p)) q • C.coact (C.coact v l) p :=
      funext (rhoP_eq A C _ P hP)
    rw [e1, ract_sumF A P _ (fun p => tens_fin A _ _)]
    simp only [tens_ract]
    simp only [coassoc' A C v L hL _ l, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i hi
    rw [← Finset.sum_smul]
    congr 1
    have := expand A (fun y => A.coord (A.antipode y * A.e l) j)
      (fun x y => by rw [A.antipode_add, add_mul, A.coord_add])
      (fun c x => by rw [A.antipode_smul, A.smul_mul, A.coord_smul, smul_eq_mul])
      (A.comul (A.e i) l) P (fun p hp => Finset.mem_biUnion.2 ⟨i, hi, hPc (i, l) p hp⟩)
    simp only [smul_eq_mul] at this
    rw [← this]
    apply Finset.sum_congr rfl
    intro p _
    ring
  simp only [inner]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul]
  have e2 : ∀ i ∈ L, ∑ l ∈ Lb, A.coord (A.antipode (A.comul (A.e i) l) * A.e l) j =
      A.counit (A.e i) * A.coord 1 j := by
    intro i hi
    rw [← coord_sum, antipode_left' A (A.e i) Lb
      (fun l hl => Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨i, hi, hCc i l hl⟩)),
      A.coord_smul]
  rw [Finset.sum_congr rfl (fun i hi => by rw [e2 i hi])]
  simp only [mul_comm (A.counit _), ← smul_smul]
  rw [← Finset.smul_sum, counit' A C v L hL]
  rfl

lemma K2 (v : V) : Phi A C.coact (rhoP A C v) = tensorOne A v := by
  funext j
  obtain ⟨L, hL⟩ := coact_cover A C v
  choose Pc hPc using fun (il : ι × ι) => cover_exists A (A.comul (A.e il.1) il.2)
  choose Cc hCc using fun i => comul_cover A (A.e i)
  choose Sc hSc using fun l => cover_exists A (A.antipode (A.e l))
  set Lb := L ∪ L.biUnion Cc
  have hLb : ∀ i, C.coact v i ≠ 0 → i ∈ Lb := fun i hi => Finset.mem_union_left _ (hL i hi)
  set Q := Lb.biUnion Sc
  have hρ : rhoP A C v = fun q => ∑ l ∈ Lb, A.coord (A.antipode (A.e l)) q • C.coact v l :=
    funext (rhoP_eq A C v Lb hLb)
  have hQ : ∀ q, rhoP A C v q ≠ 0 → q ∈ Q := by
    intro q hq
    rw [hρ] at hq
    obtain ⟨l, hl, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hq
    refine Finset.mem_biUnion.2 ⟨l, hl, hSc l q ?_⟩
    intro h0; rw [h0, zero_smul] at hne; exact hne rfl
  rw [Phi_eq A _ (good_coact A C) _ Q hQ]
  have s1 : ∀ q, C.coact (rhoP A C v q) =
      fun p => ∑ l ∈ Lb, A.coord (A.antipode (A.e l)) q • C.coact (C.coact v l) p := by
    intro q
    funext p
    rw [hρ]
    have hadd : ∀ x y, (fun w => C.coact w p) (x + y) =
        (fun w => C.coact w p) x + (fun w => C.coact w p) y := fun x y => C.coact_add x y p
    simp only []
    rw [map_fsum (fun w => C.coact w p) hadd]
    simp only [C.coact_smul]
  simp only [s1]
  have s2 : ∀ q, ract A (fun p => ∑ l ∈ Lb, A.coord (A.antipode (A.e l)) q •
      C.coact (C.coact v l) p) (A.e q) j =
      ∑ l ∈ Lb, A.coord (A.antipode (A.e l)) q • ract A (C.coact (C.coact v l)) (A.e q) j := by
    intro q
    rw [ract_sumF A Lb _ (fun l => hfs_smul _ _ (C.coact_fin _))]
    apply Finset.sum_congr rfl
    intro l _
    rw [ract_smulF A _ _ (C.coact_fin _)]
  simp only [s2]
  rw [Finset.sum_comm]
  have s3 : ∀ l ∈ Lb, ∑ q ∈ Q, A.coord (A.antipode (A.e l)) q • ract A (C.coact (C.coact v l))
      (A.e q) j = ∑ i ∈ L, A.coord (A.comul (A.e i) l * A.antipode (A.e l)) j • C.coact v i := by
    intro l hl
    rw [ract_expand A _ (C.coact_fin _) _ Q (fun q hq => Finset.mem_biUnion.2 ⟨l, hl, hSc l q hq⟩)]
    have e : C.coact (C.coact v l) = fun p => ∑ i ∈ L, A.coord (A.comul (A.e i) l) p • C.coact v i :=
      funext fun p => coassoc' A C v L hL p l
    rw [e, ract_sumF A L _ (fun i => tens_fin A _ _)]
    simp only [tens_ract]
  rw [Finset.sum_congr rfl s3, Finset.sum_comm]
  simp only [← Finset.sum_smul]
  have e2 : ∀ i ∈ L, ∑ l ∈ Lb, A.coord (A.comul (A.e i) l * A.antipode (A.e l)) j =
      A.counit (A.e i) * A.coord 1 j := by
    intro i hi
    rw [← coord_sum, antipode_right' A (A.e i) Lb
      (fun l hl => Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨i, hi, hCc i l hl⟩)),
      A.coord_smul]
  rw [Finset.sum_congr rfl (fun i hi => by rw [e2 i hi])]
  simp only [mul_comm (A.counit _), ← smul_smul]
  rw [← Finset.smul_sum, counit' A C v L hL]
  rfl


lemma Phi_t1 (v : V) : Phi A C.coact (tensorOne A v) = C.coact v :=
  funext (Phi_tensorOne A _ (good_coact A C) v)

noncomputable def descOf : DescentStr A V where
  toFun := Phi A C.coact
  invFun := Phi A (rhoP A C)
  fin := Phi_fin A _ (good_coact A C)
  inv_fin := Phi_fin A _ (good_rhoP A C)
  left_inv := fun f hf => Phi_comp A _ _ (good_rhoP A C) (good_coact A C) (K1 A C) f hf
  right_inv := fun f hf => Phi_comp A _ _ (good_coact A C) (good_rhoP A C) (K2 A C) f hf
  right_linear := Phi_rl A _ (good_coact A C)
  counit := by
    intro v L hL hc
    simp only [Phi_t1 A C] at hc ⊢
    exact C.coact_counit v L hL hc
  cocycle := by
    intro v L hL hc j l
    simp only [Phi_t1 A C] at hc ⊢
    exact C.coact_coassoc v L hL hc j l

lemma descOf_t1 (v : V) : (descOf A C).toFun (tensorOne A v) = C.coact v := Phi_t1 A C v

end Comod

lemma tensorOne_add (v w : V) :
    tensorOne A (v + w) = fun j => tensorOne A v j + tensorOne A w j := by
  funext j; simp [tensorOne, smul_add]

lemma tensorOne_smul (c : k) (v : V) :
    tensorOne A (c • v) = fun j => c • tensorOne A v j := by
  funext j; simp only [tensorOne]; rw [smul_comm]

noncomputable def comodOf (D : DescentStr A V) : ComoduleStr A V where
  coact v := D.toFun (tensorOne A v)
  coact_fin v := D.fin _ (tensorOne_fin A v)
  coact_add v w i := by
    rw [tensorOne_add A]
    exact D.right_linear.1 _ _ (tensorOne_fin A v) (tensorOne_fin A w) i
  coact_smul c v i := by
    rw [tensorOne_smul A]
    exact D.right_linear.2.1 c _ (tensorOne_fin A v) i
  coact_counit := D.counit
  coact_coassoc := D.cocycle

lemma desc_uniq (D₁ D₂ : DescentStr A V)
    (h : ∀ v, D₁.toFun (tensorOne A v) = D₂.toFun (tensorOne A v)) :
    ∀ f, HasFinSupp f → D₁.toFun f = D₂.toFun f ∧ D₁.invFun f = D₂.invFun f := by
  have ht : ∀ f, HasFinSupp f → D₁.toFun f = D₂.toFun f := by
    intro f hf
    obtain ⟨T, hT⟩ := (hfs_iff f).1 hf
    funext j
    rw [rl_decomp A _ D₁.right_linear D₁.fin f T hT, rl_decomp A _ D₂.right_linear D₂.fin f T hT]
    simp only [h]
  intro f hf
  refine ⟨ht f hf, ?_⟩
  calc D₁.invFun f = D₁.invFun (D₂.toFun (D₂.invFun f)) := by rw [D₂.right_inv f hf]
    _ = D₁.invFun (D₁.toFun (D₂.invFun f)) := by rw [ht _ (D₂.inv_fin f hf)]
    _ = D₂.invFun f := D₁.left_inv _ (D₂.inv_fin f hf)

lemma hom_iff {W : Type} [AddCommGroup W] [Module k W]
    (CV : ComoduleStr A V) (CW : ComoduleStr A W)
    (DV : DescentStr A V) (DW : DescentStr A W)
    (hV : ∀ v, DV.toFun (tensorOne A v) = CV.coact v)
    (hW : ∀ w, DW.toFun (tensorOne A w) = CW.coact w) (f : V → W) :
    IsComoduleHom CV CW f ↔ IsDescentHom DV DW f := by
  constructor
  · rintro ⟨hadd, hsm, hco⟩
    refine ⟨hadd, hsm, ?_⟩
    intro g hg i
    have f0 : f 0 = 0 := by
      have := hadd 0 0; simp only [add_zero] at this; exact left_eq_add.mp this
    obtain ⟨T, hT⟩ := (hfs_iff g).1 hg
    have hT' : ∀ j, f (g j) ≠ 0 → j ∈ T := by
      intro j hj; apply hT; intro h0; rw [h0, f0] at hj; exact hj rfl
    rw [rl_decomp A _ DW.right_linear DW.fin _ T hT', rl_decomp A _ DV.right_linear DV.fin g T hT,
      map_fsum f hadd]
    apply Finset.sum_congr rfl
    intro t _
    rw [hW, hV]
    have : CW.coact (f (g t)) = fun j => f (CV.coact (g t) j) := funext (hco (g t))
    rw [this, ract_mapF A f hadd hsm _ (CV.coact_fin _)]
  · rintro ⟨hadd, hsm, hD⟩
    refine ⟨hadd, hsm, ?_⟩
    intro x i
    have e : tensorOne A (f x) = fun j => f (tensorOne A x j) := by
      funext j; simp only [tensorOne, hsm]
    rw [← hW, e, hD _ (tensorOne_fin A x), hV]

end Hopf

/-! ## spans -/

lemma sp_iff {k V : Type} [CommRing k] [AddCommGroup V] [Module k V] (gens : List V) (x : V) :
    (∃ cs : List k, cs.length = gens.length ∧ listSum (List.zipWith (· • ·) cs gens) = x) ↔
      x ∈ Submodule.span k {g | g ∈ gens} := by
  induction gens generalizing x with
  | nil =>
    simp only [List.length_nil, List.length_eq_zero_iff, List.not_mem_nil, Set.setOf_false,
      Submodule.span_empty, Submodule.mem_bot]
    constructor
    · rintro ⟨cs, rfl, rfl⟩; rfl
    · rintro rfl; exact ⟨[], rfl, rfl⟩
  | cons g gs ih =>
    have hset : {y | y ∈ g :: gs} = insert g {y | y ∈ gs} := by
      ext y; simp
    rw [hset, Submodule.mem_span_insert]
    constructor
    · rintro ⟨cs, hl, hs⟩
      cases cs with
      | nil => simp at hl
      | cons c cs' =>
        simp only [List.length_cons, add_left_inj] at hl
        refine ⟨c, listSum (List.zipWith (· • ·) cs' gs), (ih _).1 ⟨cs', hl, rfl⟩, ?_⟩
        rw [← hs]
        rfl
    · rintro ⟨a, z, hz, rfl⟩
      obtain ⟨cs', hl, hs⟩ := (ih z).2 hz
      refine ⟨a :: cs', by simp [hl], ?_⟩
      rw [← hs]
      rfl

section Parts

variable {k H ι : Type} [CommRing k] [CommRing H] [Module k H] [DecidableEq ι]
  (A : FreeHopfAlgebra k H ι)

lemma fund (V : Type) [AddCommGroup V] [Module k V] (C : ComoduleStr A V) (v : V) :
    ∃ W : V → Prop, IsSubcomodule C W ∧ IsFinSpanned (k := k) W ∧ W v := by
  obtain ⟨L, hL⟩ := coact_cover A C v
  set gens := L.toList.map (C.coact v)
  set S := Submodule.span k {g | g ∈ gens}
  have hgen : ∀ i ∈ L, C.coact v i ∈ S := by
    intro i hi
    apply Submodule.subset_span
    exact List.mem_map.2 ⟨i, Finset.mem_toList.2 hi, rfl⟩
  have hsumL : ∀ c : ι → k, ∑ i ∈ L, c i • C.coact v i ∈ S := by
    intro c
    exact Submodule.sum_mem _ (fun i hi => Submodule.smul_mem _ _ (hgen i hi))
  refine ⟨fun x => x ∈ S, ⟨S.zero_mem, fun x y hx hy => S.add_mem hx hy,
    fun c x hx => S.smul_mem c hx, ?_⟩, ⟨gens, fun g hg => Submodule.subset_span hg,
    fun x hx => (sp_iff gens x).2 hx⟩, ?_⟩
  · intro x i hx
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨l, -, rfl⟩ := List.mem_map.1 hy
      rw [coassoc' A C v L hL]
      exact hsumL _
    | zero =>
      rw [good_zero _ C.coact_add]
      exact S.zero_mem
    | add x y _ _ hx hy =>
      rw [C.coact_add]; exact S.add_mem hx hy
    | smul a x _ hx =>
      rw [C.coact_smul]; exact S.smul_mem a hx
  · show v ∈ S
    rw [← counit' A C v L hL]
    exact hsumL _

lemma sub_eq_span {V : Type} [AddCommGroup V] [Module k V] (C : ComoduleStr A V)
    (P : V → Prop) (hP : IsSubcomodule C P) (gens : List V) (hg : ∀ g, g ∈ gens → P g)
    (x : V) : x ∈ Submodule.span k {g | g ∈ gens} → P x := by
  intro hx
  induction hx using Submodule.span_induction with
  | mem y hy => exact hg y hy
  | zero => exact hP.1
  | add x y _ _ hx hy => exact hP.2.1 x y hx hy
  | smul a x _ hx => exact hP.2.2.1 a x hx

lemma compact_iff (V : Type) [AddCommGroup V] [Module k V] (C : ComoduleStr A V) :
    IsCompactComodule C ↔ IsFinGenModule k V := by
  constructor
  · intro h
    let J := {P : V → Prop // IsSubcomodule C P ∧ IsFinSpanned (k := k) P}
    have sub0 : IsSubcomodule C (fun x => x = 0) := by
      refine ⟨rfl, ?_, ?_, ?_⟩
      · rintro x y rfl rfl; simp
      · rintro c x rfl; simp
      · rintro x i rfl; rw [good_zero _ C.coact_add]
    have fs0 : IsFinSpanned (k := k) (fun x : V => x = 0) :=
      ⟨[], by simp, fun v hv => ⟨[], rfl, by rw [hv]; rfl⟩⟩
    have hdir : ∀ j₁ j₂ : J, ∃ j₃ : J, (∀ w, j₁.1 w → j₃.1 w) ∧ (∀ w, j₂.1 w → j₃.1 w) := by
      intro j₁ j₂
      obtain ⟨g1, hg1, hs1⟩ := j₁.2.2
      obtain ⟨g2, hg2, hs2⟩ := j₂.2.2
      let S := Submodule.span k {g | g ∈ g1 ++ g2}
      have hsub : IsSubcomodule C (fun x => x ∈ S) := by
        refine ⟨S.zero_mem, fun x y hx hy => S.add_mem hx hy, fun c x hx => S.smul_mem c hx, ?_⟩
        intro x i hx
        induction hx using Submodule.span_induction with
        | mem y hy =>
          rcases List.mem_append.1 hy with hy | hy
          · have h1 := j₁.2.1.2.2.2 y i (hg1 y hy)
            obtain ⟨cs, hl, hcs⟩ := hs1 _ h1
            have := (sp_iff g1 _).1 ⟨cs, hl, hcs⟩
            exact Submodule.span_mono (fun z hz => List.mem_append_left _ hz) this
          · have h1 := j₂.2.1.2.2.2 y i (hg2 y hy)
            obtain ⟨cs, hl, hcs⟩ := hs2 _ h1
            have := (sp_iff g2 _).1 ⟨cs, hl, hcs⟩
            exact Submodule.span_mono (fun z hz => List.mem_append_right _ hz) this
        | zero => rw [good_zero _ C.coact_add]; exact S.zero_mem
        | add x y _ _ hx hy => rw [C.coact_add]; exact S.add_mem hx hy
        | smul a x _ hx => rw [C.coact_smul]; exact S.smul_mem a hx
      refine ⟨⟨fun x => x ∈ S, hsub, ⟨g1 ++ g2, fun g hg => Submodule.subset_span hg,
        fun x hx => (sp_iff _ x).2 hx⟩⟩, ?_, ?_⟩
      · intro w hw
        have := (sp_iff g1 w).1 (hs1 w hw)
        exact Submodule.span_mono (fun z hz => List.mem_append_left _ hz) this
      · intro w hw
        have := (sp_iff g2 w).1 (hs2 w hw)
        exact Submodule.span_mono (fun z hz => List.mem_append_right _ hz) this
    have hcov : ∀ w, ∃ j : J, j.1 w := by
      intro w
      obtain ⟨W, h1, h2, h3⟩ := fund A V C w
      exact ⟨⟨W, h1, h2⟩, h3⟩
    obtain ⟨j, hj⟩ := h V C J ⟨⟨fun x => x = 0, sub0, fs0⟩⟩ (fun j => j.1) (fun j => j.2.1)
      hdir hcov id ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
    obtain ⟨gens, -, hgens⟩ := j.2.2
    exact ⟨gens, fun v => hgens v (hj v)⟩
  · rintro ⟨gens, hg⟩
    intro W _ _ CW J hJ sub hsub hdir hcov f hf
    have key : ∀ L : List V, ∃ j, ∀ g ∈ L, sub j (f g) := by
      intro L
      induction L with
      | nil => exact ⟨hJ.some, fun g hg => absurd hg List.not_mem_nil⟩
      | cons g L ih =>
        obtain ⟨j1, hj1⟩ := ih
        obtain ⟨j0, hj0⟩ := hcov (f g)
        obtain ⟨j3, h31, h32⟩ := hdir j0 j1
        refine ⟨j3, fun x hx => ?_⟩
        rcases List.mem_cons.1 hx with rfl | hx
        · exact h31 _ hj0
        · exact h32 _ (hj1 x hx)
    obtain ⟨j, hj⟩ := key gens
    refine ⟨j, fun v => ?_⟩
    have hv := (sp_iff gens v).1 (hg v)
    have f0 : f 0 = 0 := by
      have := hf.1 0 0; simp only [add_zero] at this; exact left_eq_add.mp this
    induction hv using Submodule.span_induction with
    | mem y hy => exact hj y hy
    | zero => rw [f0]; exact (hsub j).1
    | add x y _ _ hx hy => rw [hf.1]; exact (hsub j).2.1 _ _ hx hy
    | smul a x _ hx => rw [hf.2.1]; exact (hsub j).2.2.1 _ _ hx

end Parts

end X188w3C

open X188w3C in
theorem OMA.solution : type_of% @OMA.S_mo_382201.main := by
  intro k H ι _ _ _ _ A
  refine ⟨fun V _ _ C v => fund A V C v, fun V _ _ C => compact_iff A V C, ?_, ?_, ?_⟩
  · intro V _ _
    refine ⟨fun C => ⟨descOf A C, descOf_t1 A C⟩, fun D => ⟨comodOf A D, fun v => rfl⟩,
      fun D₁ D₂ h => desc_uniq A D₁ D₂ h⟩
  · intro V W _ _ _ _ CV CW DV DW hV hW f
    exact hom_iff A CV CW DV DW hV hW f
  · intro V _ _ d lo hi _ _
    refine ⟨?_, ?_⟩
    · intro C hC
      refine ⟨fun n => descOf A (C n), fun n v => descOf_t1 A (C n) v, ?_, ?_⟩
      · intro n
        exact (hom_iff A (C n) (C (n + 1)) _ _ (descOf_t1 A (C n)) (descOf_t1 A (C (n + 1)))
          (d n)).1 (hC n)
      · exact forall_congr' fun n => compact_iff A (V n) (C n)
    · intro D hD
      refine ⟨fun n => comodOf A (D n), fun n v => rfl, ?_, ?_⟩
      · intro n
        exact (hom_iff A (comodOf A (D n)) (comodOf A (D (n + 1))) (D n) (D (n + 1))
          (fun v => rfl) (fun v => rfl) (d n)).2 (hD n)
      · exact forall_congr' fun n => compact_iff A (V n) (comodOf A (D n))
