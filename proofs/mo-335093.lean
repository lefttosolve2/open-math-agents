import OMAStatements.S_mo_335093

/-!
# Proof for MO 335093: Partially commutative elements in powers of augmentation ideal

Source: https://mathoverflow.net/questions/335093

We prove both directions of the characterization:
1. Backward direction (`⇐`): by the fundamental formula of Fox calculus iterated `n` times, every
   `f ∈ K[F(X)]` admits a Taylor expansion whose degree-`k` terms (`k < n`) collapse after applying
   `φ` into sums over partial-commutation trace classes `traceClass θ w`, while the remainder lies
   in `(augIdeal K θ) ^ n`.
2. Forward direction (`⇒`): we construct the truncated free partially commutative monoid algebra
   `TruncTrace K X θ m` (`m = n - 1`) and the Magnus algebra homomorphism
   `magnusHom K θ m : K[F(X, θ)] →ₐ[K] TruncTrace K X θ m` sending each generator `x̄_i` to
   `1 + X_i`. It maps `augIdeal K θ` into positive-degree elements, hence vanishes on
   `(augIdeal K θ) ^ (m + 1)`. Applying `magnusHom K θ m` to the Fox Taylor expansion extracts the
   coefficient of `w` as `∑_{ω ∈ traceClass θ w} ε(∂f/∂ω) = ε(φ(∑_{ω ∈ traceClass θ w} ∂f/∂ω))`.
-/

namespace MO335093Proof

open OMA.S_mo_335093

/-! ### Part 1: Basic properties of `aug`, `phi`, and `augIdeal` -/

private lemma aug_of {K G : Type*} [CommRing K] [Monoid G] (g : G) :
    aug K G (MonoidAlgebra.of K G g) = 1 := by
  simp [aug]

private lemma aug_single {K G : Type*} [CommRing K] [Monoid G] (g : G) (a : K) :
    aug K G (MonoidAlgebra.single g a) = a := by
  have h : MonoidAlgebra.single g a = a • MonoidAlgebra.of K G g := by
    rw [MonoidAlgebra.of_apply, MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
  rw [h, map_smul, aug_of, smul_eq_mul, mul_one]

private lemma aug_phi {X K : Type*} [CommRing K] (θ : X → X → Prop)
    (f : MonoidAlgebra K (FreeGroup X)) :
    aug K (FPCGroup X θ) (phi K θ f) = aug K (FreeGroup X) f := by
  refine MonoidAlgebra.induction_linear f ?_ ?_ ?_
  · simp
  · intro x y hx hy; simp [map_add, hx, hy]
  · intro g a
    simp only [phi, MonoidAlgebra.mapDomainAlgHom_apply,
      MonoidAlgebra.mapDomain_single, aug_single]

private lemma phi_of {X K : Type*} [CommRing K] (θ : X → X → Prop) (g : FreeGroup X) :
    phi K θ (MonoidAlgebra.of K (FreeGroup X) g) =
      MonoidAlgebra.of K (FPCGroup X θ) (QuotientGroup.mk g) := by
  change (MonoidAlgebra.mapDomainAlgHom K K (QuotientGroup.mk' (commRelSubgroup θ)))
    (MonoidAlgebra.single g 1) = MonoidAlgebra.single (QuotientGroup.mk g) 1
  simp [MonoidAlgebra.mapDomainAlgHom_apply, MonoidAlgebra.mapDomain_single]

private lemma fpc_comm {X : Type*} (θ : X → X → Prop) {a b : X} (h : θ a b ∨ θ b a) :
    (QuotientGroup.mk (FreeGroup.of a) : FPCGroup X θ) * QuotientGroup.mk (FreeGroup.of b) =
      QuotientGroup.mk (FreeGroup.of b) * QuotientGroup.mk (FreeGroup.of a) := by
  have hmem : ∀ i j : X, θ i j →
      (QuotientGroup.mk (FreeGroup.of i) : FPCGroup X θ) * QuotientGroup.mk (FreeGroup.of j) =
        QuotientGroup.mk (FreeGroup.of j) * QuotientGroup.mk (FreeGroup.of i) := by
    intro i j hij
    have hg : FreeGroup.of i * FreeGroup.of j * (FreeGroup.of i)⁻¹ * (FreeGroup.of j)⁻¹ ∈
        commRelSubgroup θ :=
      Subgroup.subset_normalClosure ⟨i, j, hij, rfl⟩
    have h1 : (QuotientGroup.mk
        (FreeGroup.of i * FreeGroup.of j * (FreeGroup.of i)⁻¹ * (FreeGroup.of j)⁻¹) :
        FPCGroup X θ) = 1 := (QuotientGroup.eq_one_iff _).mpr hg
    simp only [QuotientGroup.mk_mul, QuotientGroup.mk_inv] at h1
    calc (QuotientGroup.mk (FreeGroup.of i) : FPCGroup X θ) * QuotientGroup.mk (FreeGroup.of j)
        = (QuotientGroup.mk (FreeGroup.of i) * QuotientGroup.mk (FreeGroup.of j) *
            (QuotientGroup.mk (FreeGroup.of i))⁻¹ * (QuotientGroup.mk (FreeGroup.of j))⁻¹) *
            (QuotientGroup.mk (FreeGroup.of j) * QuotientGroup.mk (FreeGroup.of i)) := by group
      _ = 1 * (QuotientGroup.mk (FreeGroup.of j) * QuotientGroup.mk (FreeGroup.of i)) := by rw [h1]
      _ = QuotientGroup.mk (FreeGroup.of j) * QuotientGroup.mk (FreeGroup.of i) := one_mul _
  rcases h with hab | hba
  · exact hmem a b hab
  · exact (hmem b a hba).symm

private lemma augIdeal_mul_left {X K : Type*} [CommRing K] (θ : X → X → Prop)
    (r : MonoidAlgebra K (FPCGroup X θ)) {x : MonoidAlgebra K (FPCGroup X θ)}
    (hx : x ∈ augIdeal K θ) :
    r * x ∈ augIdeal K θ := by
  rw [augIdeal, LinearMap.mem_ker] at hx ⊢
  change aug K (FPCGroup X θ) x = 0 at hx
  change aug K (FPCGroup X θ) (r * x) = 0
  rw [map_mul, hx, mul_zero]

private lemma augIdeal_pow_mul_left {X K : Type*} [CommRing K] (θ : X → X → Prop)
    (n : ℕ) (hn : 1 ≤ n) (r : MonoidAlgebra K (FPCGroup X θ))
    {x : MonoidAlgebra K (FPCGroup X θ)} (hx : x ∈ (augIdeal K θ) ^ n) :
    r * x ∈ (augIdeal K θ) ^ n := by
  cases n with
  | zero => omega
  | succ m =>
    rw [pow_succ'] at hx ⊢
    refine Submodule.mul_induction_on hx ?_ ?_
    · intro a ha b hb
      rw [← mul_assoc]
      exact Submodule.mul_mem_mul (augIdeal_mul_left θ r ha) hb
    · intro y₁ y₂ h1 h2
      rw [mul_add]
      exact Submodule.add_mem _ h1 h2

/-! ### Part 2: Fox derivatives and the exact finite Taylor expansion -/

private lemma foxDeriv_zero {X K : Type*} [DecidableEq X] [CommRing K] (i : X) :
    foxDeriv (K := K) i 0 = 0 := by
  simp [foxDeriv]

private lemma foxDeriv_add {X K : Type*} [DecidableEq X] [CommRing K]
    (i : X) (f g : MonoidAlgebra K (FreeGroup X)) :
    foxDeriv i (f + g) = foxDeriv i f + foxDeriv i g := by
  unfold foxDeriv
  rw [MonoidAlgebra.coeff_add]
  exact Finsupp.sum_add_index' (fun _ => zero_smul K _) (fun _ _ _ => add_smul _ _ _)

private def elemGenerators {X K : Type*} [DecidableEq X] [CommRing K]
    (f : MonoidAlgebra K (FreeGroup X)) : Finset X :=
  f.coeff.support.biUnion fun g => ((FreeGroup.toWord g).map Prod.fst).toFinset

private lemma mem_elemGenerators_of_mem {X K : Type*} [DecidableEq X] [CommRing K]
    {f : MonoidAlgebra K (FreeGroup X)} {g : FreeGroup X} {j : X} {b : Bool}
    (hg : g ∈ f.coeff.support) (hjb : (j, b) ∈ FreeGroup.toWord g) :
    j ∈ elemGenerators f := by
  rw [elemGenerators, Finset.mem_biUnion]
  refine ⟨g, hg, ?_⟩
  rw [List.mem_toFinset, List.mem_map]
  exact ⟨(j, b), hjb, rfl⟩

private lemma foxDerivList_eq_zero_of_not_mem {X K : Type*} [DecidableEq X] [CommRing K]
    {i : X} {L : List (X × Bool)} (h : ∀ b : Bool, (i, b) ∉ L) :
    foxDerivList (K := K) i L = 0 := by
  induction L with
  | nil => rfl
  | cons p L ih =>
    rcases p with ⟨j, b⟩
    have hji : j ≠ i := fun heq => h b (by simp [heq])
    have hL : ∀ b' : Bool, (i, b') ∉ L := fun b' hm => h b' (List.mem_cons_of_mem _ hm)
    cases b <;> simp [foxDerivList, hji, ih hL]

private lemma foxDeriv_eq_zero_of_not_mem {X K : Type*} [DecidableEq X] [CommRing K]
    {S : Finset X} {f : MonoidAlgebra K (FreeGroup X)}
    (hS : elemGenerators f ⊆ S) {i : X} (hi : i ∉ S) :
    foxDeriv i f = 0 := by
  unfold foxDeriv
  rw [Finsupp.sum]
  refine Finset.sum_eq_zero fun g hg => ?_
  have hnot : ∀ b : Bool, (i, b) ∉ FreeGroup.toWord g := fun b hmem =>
    hi (hS (mem_elemGenerators_of_mem hg hmem))
  rw [foxDerivList_eq_zero_of_not_mem hnot, smul_zero]

private lemma elemGenerators_add_subset {X K : Type*} [DecidableEq X] [CommRing K]
    (f g : MonoidAlgebra K (FreeGroup X)) :
    elemGenerators (f + g) ⊆ elemGenerators f ∪ elemGenerators g := by
  intro j hj
  rw [elemGenerators, Finset.mem_biUnion] at hj
  obtain ⟨w, hw, hjw⟩ := hj
  rw [MonoidAlgebra.coeff_add] at hw
  have hw' := Finsupp.support_add hw
  rw [Finset.mem_union] at hw' ⊢
  rcases hw' with hf | hg
  · exact Or.inl (Finset.mem_biUnion.mpr ⟨w, hf, hjw⟩)
  · exact Or.inr (Finset.mem_biUnion.mpr ⟨w, hg, hjw⟩)

private lemma elemGenerators_smul_subset {X K : Type*} [DecidableEq X] [CommRing K]
    (a : K) (f : MonoidAlgebra K (FreeGroup X)) :
    elemGenerators (a • f) ⊆ elemGenerators f := by
  intro j hj
  rw [elemGenerators, Finset.mem_biUnion] at hj ⊢
  obtain ⟨w, hw, hjw⟩ := hj
  rw [MonoidAlgebra.coeff_smul] at hw
  exact ⟨w, Finsupp.support_smul hw, hjw⟩

private lemma elemGenerators_finset_sum_subset {X K : Type*} [DecidableEq X] [CommRing K]
    {ι : Type*} (s : Finset ι) (F : ι → MonoidAlgebra K (FreeGroup X)) {S : Finset X}
    (hF : ∀ a ∈ s, elemGenerators (F a) ⊆ S) :
    elemGenerators (∑ a ∈ s, F a) ⊆ S := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [elemGenerators]
  | @insert a t hat ih =>
    rw [Finset.sum_insert hat]
    refine (elemGenerators_add_subset _ _).trans (Finset.union_subset ?_ ?_)
    · exact hF a (Finset.mem_insert_self a t)
    · exact ih fun b hb => hF b (Finset.mem_insert_of_mem hb)

private lemma elemGenerators_single_subset {X K : Type*} [DecidableEq X] [CommRing K]
    (g : FreeGroup X) (a : K) {S : Finset X}
    (hg : ∀ p ∈ FreeGroup.toWord g, p.1 ∈ S) :
    elemGenerators (MonoidAlgebra.single g a) ⊆ S := by
  intro j hj
  rw [elemGenerators, Finset.mem_biUnion] at hj
  obtain ⟨w, hw, hjw⟩ := hj
  rw [MonoidAlgebra.coeff_single] at hw
  have hwg : w = g := Finset.mem_singleton.mp (Finsupp.support_single_subset hw)
  rw [hwg, List.mem_toFinset, List.mem_map] at hjw
  obtain ⟨p, hp, rfl⟩ := hjw
  exact hg p hp

private lemma elemGenerators_of_mul_subset {X K : Type*} [DecidableEq X] [CommRing K]
    {S : Finset X} {j : X} (hj : j ∈ S) {b : Bool}
    {f : MonoidAlgebra K (FreeGroup X)} (hf : elemGenerators f ⊆ S) :
    elemGenerators
      (MonoidAlgebra.of K (FreeGroup X) (FreeGroup.mk [(j, b)]) * f) ⊆ S := by
  have hmul : MonoidAlgebra.of K (FreeGroup X) (FreeGroup.mk [(j, b)]) * f =
      ∑ g ∈ f.coeff.support,
        MonoidAlgebra.single (FreeGroup.mk [(j, b)] * g) (f.coeff g) := by
    conv_lhs => rw [← MonoidAlgebra.sum_coeff_single f, Finsupp.sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [MonoidAlgebra.of_apply, MonoidAlgebra.single_mul_single, one_mul]
  rw [hmul]
  refine elemGenerators_finset_sum_subset _ _ fun g hg => ?_
  refine elemGenerators_single_subset _ _ fun p hp => ?_
  rcases p with ⟨k, c⟩
  have hmk : FreeGroup.mk [(j, b)] * g = FreeGroup.mk ((j, b) :: FreeGroup.toWord g) := by
    conv_lhs => rw [← FreeGroup.mk_toWord (x := g)]
    rw [FreeGroup.mul_mk]
    rfl
  rw [hmk, FreeGroup.toWord_mk] at hp
  have hmem := FreeGroup.reduce.red.sublist.subset hp
  rcases List.mem_cons.mp hmem with hhead | htail
  · cases hhead
    exact hj
  · exact hf (mem_elemGenerators_of_mem hg htail)

private lemma elemGenerators_foxDerivList_subset {X K : Type*} [DecidableEq X] [CommRing K]
    {S : Finset X} (i : X) {L : List (X × Bool)} (hL : ∀ p ∈ L, p.1 ∈ S) :
    elemGenerators (foxDerivList (K := K) i L) ⊆ S := by
  induction L with
  | nil =>
    simp [foxDerivList, elemGenerators]
  | cons p L ih =>
    rcases p with ⟨j, b⟩
    have hj : j ∈ S := hL (j, b) (List.mem_cons_self ..)
    have hL' : ∀ q ∈ L, q.1 ∈ S := fun q hq => hL q (List.mem_cons_of_mem _ hq)
    have hih := ih hL'
    cases b with
    | true =>
      dsimp only [foxDerivList]
      refine (elemGenerators_add_subset _ _).trans (Finset.union_subset ?_ ?_)
      · split_ifs
        · rw [MonoidAlgebra.one_def]
          refine elemGenerators_single_subset 1 1 fun q hq => ?_
          simp at hq
        · simp [elemGenerators]
      · exact elemGenerators_of_mul_subset (b := true) hj hih
    | false =>
      dsimp only [foxDerivList]
      refine (elemGenerators_add_subset _ _).trans (Finset.union_subset ?_ ?_)
      · have hneg : -(if j = i then MonoidAlgebra.of K (FreeGroup X) (FreeGroup.of j)⁻¹ else 0) =
            (-1 : K) • (if j = i then MonoidAlgebra.of K (FreeGroup X) (FreeGroup.of j)⁻¹ else 0) :=
          (neg_one_smul K _).symm
        rw [hneg]
        refine (elemGenerators_smul_subset (-1 : K) _).trans ?_
        split_ifs
        · rw [MonoidAlgebra.of_apply]
          refine elemGenerators_single_subset _ _ fun q hq => ?_
          have heq : (FreeGroup.of j)⁻¹ = FreeGroup.mk [(j, false)] := rfl
          rw [heq, FreeGroup.toWord_mk] at hq
          have hmem := FreeGroup.reduce.red.sublist.subset hq
          have hq1 : q.1 = j := by
            rw [List.mem_singleton] at hmem
            rw [hmem]
          rw [hq1]
          exact hj
        · simp [elemGenerators]
      · exact elemGenerators_of_mul_subset (b := false) hj hih

private lemma elemGenerators_foxDeriv_subset {X K : Type*} [DecidableEq X] [CommRing K]
    {S : Finset X} (i : X) {f : MonoidAlgebra K (FreeGroup X)} (hS : elemGenerators f ⊆ S) :
    elemGenerators (foxDeriv i f) ⊆ S := by
  unfold foxDeriv
  rw [Finsupp.sum]
  refine elemGenerators_finset_sum_subset _ _ fun g hg => ?_
  refine (elemGenerators_smul_subset _ _).trans ?_
  refine elemGenerators_foxDerivList_subset i fun p hp => ?_
  exact hS (mem_elemGenerators_of_mem hg hp)

private lemma elemGenerators_foxDerivWord_subset {X K : Type*} [DecidableEq X] [CommRing K]
    {S : Finset X} (ω : List X) {f : MonoidAlgebra K (FreeGroup X)}
    (hS : elemGenerators f ⊆ S) :
    elemGenerators (foxDerivWord ω f) ⊆ S := by
  induction ω with
  | nil => exact hS
  | cons i ω ih => exact elemGenerators_foxDeriv_subset i ih

private lemma foxDerivWord_eq_zero_of_not_mem {X K : Type*} [DecidableEq X] [CommRing K]
    {S : Finset X} {ω : List X} {f : MonoidAlgebra K (FreeGroup X)}
    (hS : elemGenerators f ⊆ S) (hnot : ∃ a ∈ ω, a ∉ S) :
    foxDerivWord ω f = 0 := by
  induction ω with
  | nil =>
    rcases hnot with ⟨a, ha, _⟩
    cases ha
  | cons i ω ih =>
    rcases hnot with ⟨a, ha, haS⟩
    rcases List.mem_cons.mp ha with rfl | haω
    · exact foxDeriv_eq_zero_of_not_mem (elemGenerators_foxDerivWord_subset ω hS) haS
    · rw [foxDerivWord, ih ⟨a, haω, haS⟩, foxDeriv_zero]

private noncomputable def genSub {X : Type*} (K : Type*) [CommRing K] (i : X) :
    MonoidAlgebra K (FreeGroup X) :=
  MonoidAlgebra.of K (FreeGroup X) (FreeGroup.of i) - 1

private noncomputable def wordProd {X : Type*} (K : Type*) [CommRing K] :
    List X → MonoidAlgebra K (FreeGroup X)
  | [] => 1
  | i :: ω => genSub K i * wordProd K ω

private lemma fox_fundamental_list {X K : Type*} [DecidableEq X] [CommRing K]
    {S : Finset X} (L : List (X × Bool)) (hL : ∀ p ∈ L, p.1 ∈ S) :
    MonoidAlgebra.of K (FreeGroup X) (FreeGroup.mk L) - 1 =
      ∑ i ∈ S, foxDerivList (K := K) i L * genSub K i := by
  induction L with
  | nil =>
    rw [← FreeGroup.one_eq_mk, map_one, sub_self]
    simp [foxDerivList]
  | cons p L ih =>
    rcases p with ⟨j, b⟩
    have hj : j ∈ S := hL (j, b) (List.mem_cons_self ..)
    have hih := ih fun q hq => hL q (List.mem_cons_of_mem _ hq)
    cases b with
    | true =>
      have hmk : FreeGroup.mk ((j, true) :: L) = FreeGroup.of j * FreeGroup.mk L := by
        rw [show (j, true) :: L = [(j, true)] ++ L from rfl, ← FreeGroup.mul_mk]
        rfl
      calc MonoidAlgebra.of K (FreeGroup X) (FreeGroup.mk ((j, true) :: L)) - 1
          = genSub K j + MonoidAlgebra.of K (FreeGroup X) (FreeGroup.of j) *
              (MonoidAlgebra.of K (FreeGroup X) (FreeGroup.mk L) - 1) := by
            rw [hmk, map_mul, genSub, mul_sub, mul_one]
            abel
        _ = (∑ i ∈ S, (if j = i then (1 : MonoidAlgebra K (FreeGroup X)) else 0) * genSub K i) +
            MonoidAlgebra.of K (FreeGroup X) (FreeGroup.of j) *
              ∑ i ∈ S, foxDerivList (K := K) i L * genSub K i := by
            rw [hih]
            congr 1
            symm
            rw [Finset.sum_eq_single j]
            · rw [if_pos rfl, one_mul]
            · intro i _ hij; rw [if_neg hij.symm, zero_mul]
            · intro h; exact (h hj).elim
        _ = ∑ i ∈ S, foxDerivList (K := K) i ((j, true) :: L) * genSub K i := by
            rw [Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ => ?_
            simp only [foxDerivList, add_mul, mul_assoc]
    | false =>
      have hmk : FreeGroup.mk ((j, false) :: L) = (FreeGroup.of j)⁻¹ * FreeGroup.mk L := by
        rw [show (j, false) :: L = [(j, false)] ++ L from rfl, ← FreeGroup.mul_mk]
        rfl
      have hinv : MonoidAlgebra.of K (FreeGroup X) (FreeGroup.of j)⁻¹ *
          MonoidAlgebra.of K (FreeGroup X) (FreeGroup.of j) = 1 := by
        rw [← map_mul, inv_mul_cancel, map_one]
      calc MonoidAlgebra.of K (FreeGroup X) (FreeGroup.mk ((j, false) :: L)) - 1
          = -(MonoidAlgebra.of K (FreeGroup X) (FreeGroup.of j)⁻¹) * genSub K j +
              MonoidAlgebra.of K (FreeGroup X) (FreeGroup.of j)⁻¹ *
                (MonoidAlgebra.of K (FreeGroup X) (FreeGroup.mk L) - 1) := by
            rw [hmk, map_mul, genSub, mul_sub, mul_sub, neg_mul, mul_one, mul_one, hinv]
            abel
        _ = (∑ i ∈ S,
              -(if j = i then MonoidAlgebra.of K (FreeGroup X) (FreeGroup.of j)⁻¹ else 0) *
                genSub K i) +
            MonoidAlgebra.of K (FreeGroup X) (FreeGroup.of j)⁻¹ *
              ∑ i ∈ S, foxDerivList (K := K) i L * genSub K i := by
            rw [hih]
            congr 1
            symm
            rw [Finset.sum_eq_single j]
            · rw [if_pos rfl]
            · intro i _ hij; rw [if_neg hij.symm, neg_zero, zero_mul]
            · intro h; exact (h hj).elim
        _ = ∑ i ∈ S, foxDerivList (K := K) i ((j, false) :: L) * genSub K i := by
            rw [Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ => ?_
            simp only [foxDerivList, add_mul, mul_assoc]

private lemma fox_fundamental {X K : Type*} [DecidableEq X] [CommRing K]
    {S : Finset X} (f : MonoidAlgebra K (FreeGroup X)) (hS : elemGenerators f ⊆ S) :
    f = aug K (FreeGroup X) f • (1 : MonoidAlgebra K (FreeGroup X)) +
      ∑ i ∈ S, foxDeriv i f * genSub K i := by
  have hf_sum : f = ∑ g ∈ f.coeff.support, f.coeff g • MonoidAlgebra.of K (FreeGroup X) g := by
    conv_lhs => rw [← MonoidAlgebra.sum_coeff_single f, Finsupp.sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [MonoidAlgebra.of_apply, MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
  have haug_sum : aug K (FreeGroup X) f = ∑ g ∈ f.coeff.support, f.coeff g := by
    conv_lhs => rw [hf_sum]
    rw [map_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [map_smul, aug_of, smul_eq_mul, mul_one]
  have hsub : f - aug K (FreeGroup X) f • (1 : MonoidAlgebra K (FreeGroup X)) =
      ∑ g ∈ f.coeff.support, f.coeff g • (MonoidAlgebra.of K (FreeGroup X) g - 1) := by
    conv_lhs => rw [haug_sum]
    conv_lhs => arg 1; rw [hf_sum]
    rw [Finset.sum_smul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun g _ => (smul_sub _ _ _).symm
  have hfox : ∑ i ∈ S, foxDeriv i f * genSub K i =
      ∑ g ∈ f.coeff.support, f.coeff g • (MonoidAlgebra.of K (FreeGroup X) g - 1) := by
    calc ∑ i ∈ S, foxDeriv i f * genSub K i
        = ∑ i ∈ S, (∑ g ∈ f.coeff.support,
            f.coeff g • foxDerivList (K := K) i (FreeGroup.toWord g)) * genSub K i := by
          refine Finset.sum_congr rfl fun i _ => by rw [foxDeriv, Finsupp.sum]
      _ = ∑ i ∈ S, ∑ g ∈ f.coeff.support,
            f.coeff g • (foxDerivList (K := K) i (FreeGroup.toWord g) * genSub K i) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun g _ => by rw [smul_mul_assoc]
      _ = ∑ g ∈ f.coeff.support, f.coeff g •
            ∑ i ∈ S, foxDerivList (K := K) i (FreeGroup.toWord g) * genSub K i := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun g _ => by rw [Finset.smul_sum]
      _ = ∑ g ∈ f.coeff.support, f.coeff g • (MonoidAlgebra.of K (FreeGroup X) g - 1) := by
          refine Finset.sum_congr rfl fun g hg => ?_
          have hgS : ∀ p ∈ FreeGroup.toWord g, p.1 ∈ S := fun p hp =>
            hS (mem_elemGenerators_of_mem hg hp)
          rw [← fox_fundamental_list (FreeGroup.toWord g) hgS, FreeGroup.mk_toWord]
  rw [hfox, ← hsub]
  abel

private def wordsOfLen {X : Type*} [DecidableEq X] (S : Finset X) : ℕ → Finset (List X)
  | 0 => {[]}
  | k + 1 => S.biUnion fun i => (wordsOfLen S k).image (List.cons i)

private lemma mem_wordsOfLen {X : Type*} [DecidableEq X] {S : Finset X} {k : ℕ} {w : List X} :
    w ∈ wordsOfLen S k ↔ w.length = k ∧ ∀ a ∈ w, a ∈ S := by
  induction k generalizing w with
  | zero =>
    simp only [wordsOfLen, Finset.mem_singleton, List.length_eq_zero_iff]
    constructor
    · rintro rfl; exact ⟨rfl, fun a ha => by cases ha⟩
    · rintro ⟨rfl, _⟩; rfl
  | succ k ih =>
    simp only [wordsOfLen, Finset.mem_biUnion, Finset.mem_image]
    constructor
    · rintro ⟨i, hi, u, hu, rfl⟩
      rw [ih] at hu
      refine ⟨by simp [hu.1], fun a ha => ?_⟩
      rcases List.mem_cons.mp ha with rfl | hau
      · exact hi
      · exact hu.2 a hau
    · rintro ⟨hlen, hall⟩
      cases w with
      | nil => simp at hlen
      | cons i u =>
        refine ⟨i, hall i (List.mem_cons_self ..), u, ?_, rfl⟩
        rw [ih]
        exact ⟨by simpa using hlen, fun a ha => hall a (List.mem_cons_of_mem _ ha)⟩

private lemma sum_wordsOfLen_succ {X M : Type*} [DecidableEq X] [AddCommMonoid M]
    (S : Finset X) (k : ℕ) (F : List X → M) :
    ∑ w ∈ wordsOfLen S (k + 1), F w = ∑ i ∈ S, ∑ u ∈ wordsOfLen S k, F (i :: u) := by
  change ∑ w ∈ S.biUnion (fun i => (wordsOfLen S k).image (List.cons i)), F w = _
  rw [Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun i _ => ?_
    exact Finset.sum_image (fun u _ v _ huv => (List.cons.inj huv).2)
  · intro i _ j _ hij
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    rintro w hw1 hw2
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hw1
    obtain ⟨v, _, hveq⟩ := Finset.mem_image.mp hw2
    exact hij (List.cons.inj hveq).1.symm

private lemma fox_taylor {X K : Type*} [DecidableEq X] [CommRing K]
    {S : Finset X} (f : MonoidAlgebra K (FreeGroup X)) (hS : elemGenerators f ⊆ S) (n : ℕ) :
    f = (∑ k ∈ Finset.range n,
          ∑ ω ∈ wordsOfLen S k, aug K (FreeGroup X) (foxDerivWord ω f) • wordProd K ω) +
        ∑ ω ∈ wordsOfLen S n, foxDerivWord ω f * wordProd K ω := by
  induction n with
  | zero =>
    simp [wordsOfLen, foxDerivWord, wordProd]
  | succ n ih =>
    rw [Finset.sum_range_succ, add_assoc]
    conv_lhs => rw [ih]
    congr 1
    have hstep : ∑ ω ∈ wordsOfLen S n, foxDerivWord ω f * wordProd K ω =
        (∑ ω ∈ wordsOfLen S n, aug K (FreeGroup X) (foxDerivWord ω f) • wordProd K ω) +
        ∑ ω ∈ wordsOfLen S (n + 1), foxDerivWord ω f * wordProd K ω := by
      have hexp : ∀ ω ∈ wordsOfLen S n,
          foxDerivWord ω f * wordProd K ω =
            aug K (FreeGroup X) (foxDerivWord ω f) • wordProd K ω +
            ∑ i ∈ S, foxDerivWord (i :: ω) f * wordProd K (i :: ω) := by
        intro ω _
        have hωS : elemGenerators (foxDerivWord ω f) ⊆ S :=
          elemGenerators_foxDerivWord_subset ω hS
        conv_lhs => rw [fox_fundamental (foxDerivWord ω f) hωS]
        rw [add_mul, smul_mul_assoc, one_mul, Finset.sum_mul]
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [foxDerivWord, wordProd, mul_assoc]
      rw [Finset.sum_congr rfl hexp, Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_comm]
      exact (sum_wordsOfLen_succ S n (fun ω => foxDerivWord ω f * wordProd K ω)).symm
    exact hstep

/-! ### Part 3: Trace monoid, equivalence classes, and backward direction -/

private lemma traceStep_perm {X : Type*} {θ : X → X → Prop} {w₁ w₂ : List X}
    (h : TraceStep θ w₁ w₂) : w₁.Perm w₂ := by
  cases h with
  | swap u v a b _ =>
    exact List.Perm.append_left u (List.Perm.swap b a v)

private lemma traceEquiv_perm {X : Type*} {θ : X → X → Prop} {w₁ w₂ : List X}
    (h : TraceEquiv θ w₁ w₂) : w₁.Perm w₂ := by
  induction h with
  | rel _ _ hs => exact traceStep_perm hs
  | refl _ => exact List.Perm.refl _
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2

private lemma traceEquiv_length {X : Type*} {θ : X → X → Prop} {w₁ w₂ : List X}
    (h : TraceEquiv θ w₁ w₂) : w₁.length = w₂.length :=
  (traceEquiv_perm h).length_eq

private lemma mem_traceClass_iff {X : Type*} [DecidableEq X] (θ : X → X → Prop)
    (w ω : List X) :
    ω ∈ traceClass θ w ↔ TraceEquiv θ w ω := by
  unfold traceClass
  rw [@Finset.mem_filter _ _ (Classical.decPred _), List.mem_toFinset, List.mem_permutations]
  exact ⟨fun h => h.2, fun h => ⟨(traceEquiv_perm h).symm, h⟩⟩

private lemma traceStep_append_left {X : Type*} {θ : X → X → Prop} (z : List X)
    {w₁ w₂ : List X} (h : TraceStep θ w₁ w₂) :
    TraceStep θ (z ++ w₁) (z ++ w₂) := by
  cases h with
  | swap u v a b hab =>
    simpa [List.append_assoc] using TraceStep.swap (z ++ u) v a b hab

private lemma traceStep_append_right {X : Type*} {θ : X → X → Prop} (z : List X)
    {w₁ w₂ : List X} (h : TraceStep θ w₁ w₂) :
    TraceStep θ (w₁ ++ z) (w₂ ++ z) := by
  cases h with
  | swap u v a b hab =>
    simpa [List.append_assoc] using TraceStep.swap u (v ++ z) a b hab

private lemma traceEquiv_append_right {X : Type*} {θ : X → X → Prop} (z : List X)
    {u₁ u₂ : List X} (hu : TraceEquiv θ u₁ u₂) :
    TraceEquiv θ (u₁ ++ z) (u₂ ++ z) := by
  induction hu with
  | rel _ _ hs => exact Relation.EqvGen.rel _ _ (traceStep_append_right z hs)
  | refl _ => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2

private lemma traceEquiv_append_left {X : Type*} {θ : X → X → Prop} (z : List X)
    {v₁ v₂ : List X} (hv : TraceEquiv θ v₁ v₂) :
    TraceEquiv θ (z ++ v₁) (z ++ v₂) := by
  induction hv with
  | rel _ _ hs => exact Relation.EqvGen.rel _ _ (traceStep_append_left z hs)
  | refl _ => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2

private lemma traceEquiv_append {X : Type*} {θ : X → X → Prop}
    {u₁ u₂ v₁ v₂ : List X} (hu : TraceEquiv θ u₁ u₂) (hv : TraceEquiv θ v₁ v₂) :
    TraceEquiv θ (u₁ ++ v₁) (u₂ ++ v₂) :=
  Relation.EqvGen.trans _ _ _ (traceEquiv_append_right v₁ hu) (traceEquiv_append_left u₂ hv)

private lemma wordProd_append {X K : Type*} [CommRing K] (u v : List X) :
    wordProd K (u ++ v) = wordProd K u * wordProd K v := by
  induction u with
  | nil => simp [wordProd]
  | cons i u ih => simp [wordProd, ih, mul_assoc]

private lemma phi_wordProd_congr {X K : Type*} [CommRing K] (θ : X → X → Prop)
    {w₁ w₂ : List X} (h : TraceEquiv θ w₁ w₂) :
    phi K θ (wordProd K w₁) = phi K θ (wordProd K w₂) := by
  induction h with
  | rel _ _ hs =>
    cases hs with
    | swap u v a b hab =>
      have hcomm : phi K θ (genSub K a) * phi K θ (genSub K b) =
          phi K θ (genSub K b) * phi K θ (genSub K a) := by
        simp only [genSub, map_sub, map_one, phi_of, sub_mul, mul_sub, one_mul, mul_one,
          ← map_mul, fpc_comm θ hab]
        abel
      simp only [wordProd_append, wordProd, map_mul]
      calc phi K θ (wordProd K u) *
            (phi K θ (genSub K a) * (phi K θ (genSub K b) * phi K θ (wordProd K v)))
          = phi K θ (wordProd K u) *
            ((phi K θ (genSub K a) * phi K θ (genSub K b)) * phi K θ (wordProd K v)) := by
            simp only [mul_assoc]
        _ = phi K θ (wordProd K u) *
            ((phi K θ (genSub K b) * phi K θ (genSub K a)) * phi K θ (wordProd K v)) := by
            rw [hcomm]
        _ = phi K θ (wordProd K u) *
            (phi K θ (genSub K b) * (phi K θ (genSub K a) * phi K θ (wordProd K v))) := by
            simp only [mul_assoc]
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2

private lemma phi_wordProd_mem_augIdeal_pow {X K : Type*} [CommRing K] (θ : X → X → Prop)
    (w : List X) :
    phi K θ (wordProd K w) ∈ (augIdeal K θ) ^ w.length := by
  induction w with
  | nil =>
    simp only [wordProd, List.length_nil, pow_zero, map_one]
    exact Submodule.mem_one.mpr ⟨1, map_one _⟩
  | cons i w ih =>
    simp only [wordProd, List.length_cons, map_mul, pow_succ']
    have hi : phi K θ (genSub K i) ∈ augIdeal K θ := by
      rw [augIdeal, LinearMap.mem_ker]
      change aug K (FPCGroup X θ) (phi K θ (genSub K i)) = 0
      rw [aug_phi, genSub, map_sub, aug_of, map_one, sub_self]
    exact Submodule.mul_mem_mul hi ih

private def traceSetoid {X : Type*} (θ : X → X → Prop) : Setoid (List X) where
  r := TraceEquiv θ
  iseqv := Relation.EqvGen.is_equivalence (TraceStep θ)

private def TraceMonoid (X : Type*) (θ : X → X → Prop) : Type _ :=
  Quotient (traceSetoid θ)

private def TraceMonoid.mk {X : Type*} {θ : X → X → Prop} (w : List X) : TraceMonoid X θ :=
  Quotient.mk (traceSetoid θ) w

private lemma TraceMonoid.mk_eq_mk {X : Type*} {θ : X → X → Prop} {u v : List X} :
    TraceMonoid.mk (θ := θ) u = TraceMonoid.mk v ↔ TraceEquiv θ u v :=
  Quotient.eq (r := traceSetoid θ)

private def TraceMonoid.length {X : Type*} {θ : X → X → Prop} : TraceMonoid X θ → ℕ :=
  Quotient.lift List.length fun _ _ h => traceEquiv_length h

private lemma TraceMonoid.length_mk {X : Type*} {θ : X → X → Prop} (w : List X) :
    (TraceMonoid.mk (θ := θ) w).length = w.length := rfl

private def TraceMonoid.mulFn {X : Type*} {θ : X → X → Prop} :
    TraceMonoid X θ → TraceMonoid X θ → TraceMonoid X θ :=
  Quotient.lift₂ (fun u v => TraceMonoid.mk (u ++ v))
    fun _ _ _ _ hu hv => Quotient.sound (traceEquiv_append hu hv)

private lemma TraceMonoid.mulFn_assoc {X : Type*} {θ : X → X → Prop}
    (a b c : TraceMonoid X θ) :
    TraceMonoid.mulFn (TraceMonoid.mulFn a b) c =
      TraceMonoid.mulFn a (TraceMonoid.mulFn b c) := by
  refine Quotient.inductionOn₃ a b c fun u v w => ?_
  exact TraceMonoid.mk_eq_mk.mpr (by rw [List.append_assoc]; exact Relation.EqvGen.refl _)

private lemma TraceMonoid.one_mulFn {X : Type*} {θ : X → X → Prop} (a : TraceMonoid X θ) :
    TraceMonoid.mulFn (TraceMonoid.mk []) a = a := by
  refine Quotient.inductionOn a fun u => ?_
  exact TraceMonoid.mk_eq_mk.mpr (by rw [List.nil_append]; exact Relation.EqvGen.refl _)

private lemma TraceMonoid.mulFn_one {X : Type*} {θ : X → X → Prop} (a : TraceMonoid X θ) :
    TraceMonoid.mulFn a (TraceMonoid.mk []) = a := by
  refine Quotient.inductionOn a fun u => ?_
  exact TraceMonoid.mk_eq_mk.mpr (by rw [List.append_nil]; exact Relation.EqvGen.refl _)

private instance instMonoidTraceMonoid {X : Type*} {θ : X → X → Prop} :
    Monoid (TraceMonoid X θ) where
  one := TraceMonoid.mk []
  mul := TraceMonoid.mulFn
  mul_assoc := TraceMonoid.mulFn_assoc
  one_mul := TraceMonoid.one_mulFn
  mul_one := TraceMonoid.mulFn_one

private lemma TraceMonoid.mk_mul {X : Type*} {θ : X → X → Prop} (u v : List X) :
    TraceMonoid.mk (θ := θ) u * TraceMonoid.mk v = TraceMonoid.mk (u ++ v) := rfl

private lemma TraceMonoid.length_one {X : Type*} {θ : X → X → Prop} :
    (1 : TraceMonoid X θ).length = 0 := rfl

private lemma TraceMonoid.length_mul {X : Type*} {θ : X → X → Prop}
    (a b : TraceMonoid X θ) :
    (a * b).length = a.length + b.length := by
  refine Quotient.inductionOn₂ a b fun u v => ?_
  exact List.length_append

private lemma TraceMonoid.eq_one_of_length_zero {X : Type*} {θ : X → X → Prop}
    {a : TraceMonoid X θ} (h : a.length = 0) : a = 1 := by
  refine Quotient.inductionOn a (fun u hu => ?_) h
  have : u = [] := List.eq_nil_of_length_eq_zero hu
  subst this
  rfl

private lemma backward_dir {X K : Type*} [DecidableEq X] [CommRing K]
    (θ : X → X → Prop) (n : ℕ) (hn : 1 ≤ n) (f : MonoidAlgebra K (FreeGroup X))
    (hvanish : ∀ w : List X, w.length ≤ n - 1 →
      aug K (FPCGroup X θ) (phi K θ (∑ ω ∈ traceClass θ w, foxDerivWord ω f)) = 0) :
    phi K θ f ∈ (augIdeal K θ) ^ n := by
  classical
  let S := elemGenerators f
  have hT := fox_taylor f (Finset.Subset.refl S) n
  have hphiT : phi K θ f =
      (∑ k ∈ Finset.range n,
        ∑ ω ∈ wordsOfLen S k,
          aug K (FreeGroup X) (foxDerivWord ω f) • phi K θ (wordProd K ω)) +
      ∑ ω ∈ wordsOfLen S n,
        phi K θ (foxDerivWord ω f) * phi K θ (wordProd K ω) := by
    conv_lhs => rw [hT]
    simp only [map_add, map_sum, map_smul, map_mul]
  have hfirst_zero : ∀ k ∈ Finset.range n,
      ∑ ω ∈ wordsOfLen S k,
        aug K (FreeGroup X) (foxDerivWord ω f) • phi K θ (wordProd K ω) = 0 := by
    intro k hk
    rw [Finset.mem_range] at hk
    have hk_le : k ≤ n - 1 := by omega
    rw [← Finset.sum_fiberwise_of_maps_to
      (g := fun ω : List X => TraceMonoid.mk (θ := θ) ω)
      (t := (wordsOfLen S k).image (TraceMonoid.mk (θ := θ)))
      (fun ω hω => Finset.mem_image_of_mem _ hω)]
    refine Finset.sum_eq_zero fun t ht => ?_
    obtain ⟨w, hwS, rfl⟩ := Finset.mem_image.mp ht
    have hw_len : w.length = k := (mem_wordsOfLen.mp hwS).1
    have hfib : (wordsOfLen S k).filter
        (fun ω => TraceMonoid.mk (θ := θ) ω = TraceMonoid.mk w) = traceClass θ w := by
      ext ω
      rw [Finset.mem_filter, mem_traceClass_iff, TraceMonoid.mk_eq_mk]
      constructor
      · exact fun h => Relation.EqvGen.symm _ _ h.2
      · intro h
        refine ⟨?_, Relation.EqvGen.symm _ _ h⟩
        rw [mem_wordsOfLen]
        have hperm := traceEquiv_perm h
        exact ⟨hperm.length_eq.symm.trans hw_len,
          fun a ha => (mem_wordsOfLen.mp hwS).2 a (hperm.symm.subset ha)⟩
    rw [hfib]
    have hcongr : ∀ ω ∈ traceClass θ w,
        aug K (FreeGroup X) (foxDerivWord ω f) • phi K θ (wordProd K ω) =
        aug K (FreeGroup X) (foxDerivWord ω f) • phi K θ (wordProd K w) := by
      intro ω hω
      rw [phi_wordProd_congr θ (Relation.EqvGen.symm _ _ ((mem_traceClass_iff θ w ω).mp hω))]
    rw [Finset.sum_congr rfl hcongr, ← Finset.sum_smul]
    have hsum0 : ∑ ω ∈ traceClass θ w, aug K (FreeGroup X) (foxDerivWord ω f) = 0 := by
      have hv := hvanish w (hw_len ▸ hk_le)
      rwa [aug_phi, map_sum] at hv
    rw [hsum0, zero_smul]
  rw [hphiT, Finset.sum_eq_zero hfirst_zero, zero_add]
  refine Submodule.sum_mem _ fun ω hω => ?_
  have hlen : ω.length = n := (mem_wordsOfLen.mp hω).1
  have hmem : phi K θ (wordProd K ω) ∈ (augIdeal K θ) ^ n := by
    rw [← hlen]
    exact phi_wordProd_mem_augIdeal_pow θ ω
  exact augIdeal_pow_mul_left θ n hn _ hmem

/-! ### Part 4: Truncated Magnus algebra and forward direction -/

private abbrev TruncIdx (X : Type*) (θ : X → X → Prop) (m : ℕ) : Type _ :=
  {t : TraceMonoid X θ // t.length ≤ m}

private structure TruncTrace (K X : Type*) [CommRing K] (θ : X → X → Prop) (m : ℕ) where
  coeff : TruncIdx X θ m →₀ K

private lemma TruncTrace.ext {K X : Type*} [CommRing K] {θ : X → X → Prop} {m : ℕ}
    {a b : TruncTrace K X θ m} (h : ∀ s, a.coeff s = b.coeff s) : a = b := by
  cases a; cases b
  congr 1
  exact Finsupp.ext h

private lemma TruncTrace.eq_iff {K X : Type*} [CommRing K] {θ : X → X → Prop} {m : ℕ}
    {a b : TruncTrace K X θ m} : a = b ↔ a.coeff = b.coeff := by
  cases a; cases b; simp

private noncomputable def truncSingle {K X : Type*} [CommRing K] {θ : X → X → Prop} {m : ℕ}
    (s : TruncIdx X θ m) (a : K) : TruncTrace K X θ m :=
  ⟨Finsupp.single s a⟩

private noncomputable def truncAdd {K X : Type*} [CommRing K] {θ : X → X → Prop} {m : ℕ}
    (a b : TruncTrace K X θ m) : TruncTrace K X θ m :=
  ⟨a.coeff + b.coeff⟩

private noncomputable def truncNeg {K X : Type*} [CommRing K] {θ : X → X → Prop} {m : ℕ}
    (a : TruncTrace K X θ m) : TruncTrace K X θ m :=
  ⟨-a.coeff⟩

private noncomputable def truncNsmul {K X : Type*} [CommRing K] {θ : X → X → Prop} {m : ℕ}
    (n : ℕ) (a : TruncTrace K X θ m) : TruncTrace K X θ m :=
  ⟨n • a.coeff⟩

private noncomputable def truncZsmul {K X : Type*} [CommRing K] {θ : X → X → Prop} {m : ℕ}
    (n : ℤ) (a : TruncTrace K X θ m) : TruncTrace K X θ m :=
  ⟨n • a.coeff⟩

private noncomputable def truncSmul {K X : Type*} [CommRing K] {θ : X → X → Prop} {m : ℕ}
    (r : K) (a : TruncTrace K X θ m) : TruncTrace K X θ m :=
  ⟨r • a.coeff⟩

private lemma truncAdd_assoc {K X : Type*} [CommRing K] {θ : X → X → Prop} {m : ℕ}
    (a b c : TruncTrace K X θ m) :
    truncAdd (truncAdd a b) c = truncAdd a (truncAdd b c) :=
  TruncTrace.eq_iff.mpr (add_assoc a.coeff b.coeff c.coeff)

private lemma truncZero_add {K X : Type*} [CommRing K] {θ : X → X → Prop} {m : ℕ}
    (a : TruncTrace K X θ m) : truncAdd ⟨0⟩ a = a :=
  TruncTrace.eq_iff.mpr (zero_add a.coeff)

private lemma truncAdd_zero {K X : Type*} [CommRing K] {θ : X → X → Prop} {m : ℕ}
    (a : TruncTrace K X θ m) : truncAdd a ⟨0⟩ = a :=
  TruncTrace.eq_iff.mpr (add_zero a.coeff)

private lemma truncAdd_comm {K X : Type*} [CommRing K] {θ : X → X → Prop} {m : ℕ}
    (a b : TruncTrace K X θ m) : truncAdd a b = truncAdd b a :=
  TruncTrace.eq_iff.mpr (add_comm a.coeff b.coeff)

private lemma truncNeg_add_cancel {K X : Type*} [CommRing K] {θ : X → X → Prop} {m : ℕ}
    (a : TruncTrace K X θ m) : truncAdd (truncNeg a) a = ⟨0⟩ :=
  TruncTrace.eq_iff.mpr (neg_add_cancel a.coeff)

private lemma truncNsmul_zero {K X : Type*} [CommRing K] {θ : X → X → Prop} {m : ℕ}
    (a : TruncTrace K X θ m) : truncNsmul 0 a = ⟨0⟩ :=
  TruncTrace.eq_iff.mpr (zero_nsmul a.coeff)

private lemma truncNsmul_succ {K X : Type*} [CommRing K] {θ : X → X → Prop} {m : ℕ}
    (n : ℕ) (a : TruncTrace K X θ m) :
    truncNsmul (n + 1) a = truncAdd (truncNsmul n a) a :=
  TruncTrace.eq_iff.mpr (succ_nsmul a.coeff n)

private lemma truncZsmul_zero' {K X : Type*} [CommRing K] {θ : X → X → Prop} {m : ℕ}
    (a : TruncTrace K X θ m) : truncZsmul 0 a = ⟨0⟩ :=
  TruncTrace.eq_iff.mpr (zero_zsmul a.coeff)

private lemma truncZsmul_succ' {K X : Type*} [CommRing K] {θ : X → X → Prop} {m : ℕ}
    (n : ℕ) (a : TruncTrace K X θ m) :
    truncZsmul (Int.ofNat n.succ) a = truncAdd (truncZsmul (Int.ofNat n) a) a := by
  apply TruncTrace.eq_iff.mpr
  change ((n + 1 : ℕ) : ℤ) • a.coeff = (n : ℤ) • a.coeff + a.coeff
  rw [Nat.cast_add, Nat.cast_one, add_zsmul, one_zsmul]

private lemma truncZsmul_neg' {K X : Type*} [CommRing K] {θ : X → X → Prop} {m : ℕ}
    (n : ℕ) (a : TruncTrace K X θ m) :
    truncZsmul (Int.negSucc n) a = truncNeg (truncZsmul (↑(n + 1)) a) := by
  apply TruncTrace.eq_iff.mpr
  change (Int.negSucc n) • a.coeff = -(((n + 1 : ℕ) : ℤ) • a.coeff)
  rw [Int.negSucc_eq, neg_zsmul, Nat.cast_add, Nat.cast_one]

private noncomputable instance instAddCommGroupTruncTrace
    {K X : Type*} [CommRing K] {θ : X → X → Prop} {m : ℕ} :
    AddCommGroup (TruncTrace K X θ m) where
  add := truncAdd
  zero := ⟨0⟩
  neg := truncNeg
  add_assoc := truncAdd_assoc
  zero_add := truncZero_add
  add_zero := truncAdd_zero
  add_comm := truncAdd_comm
  neg_add_cancel := truncNeg_add_cancel
  nsmul := truncNsmul
  nsmul_zero := truncNsmul_zero
  nsmul_succ := truncNsmul_succ
  zsmul := truncZsmul
  zsmul_zero' := truncZsmul_zero'
  zsmul_succ' := truncZsmul_succ'
  zsmul_neg' := truncZsmul_neg'

private lemma trunc_coeff_zero {K X : Type*} [CommRing K] {θ : X → X → Prop} {m : ℕ} :
    (0 : TruncTrace K X θ m).coeff = 0 := rfl

private lemma trunc_coeff_add {K X : Type*} [CommRing K] {θ : X → X → Prop} {m : ℕ}
    (a b : TruncTrace K X θ m) : (a + b).coeff = a.coeff + b.coeff := rfl

private lemma trunc_coeff_finset_sum {K X : Type*} [CommRing K] {θ : X → X → Prop} {m : ℕ}
    {ι : Type*} (s : Finset ι) (F : ι → TruncTrace K X θ m) :
    (∑ i ∈ s, F i).coeff = ∑ i ∈ s, (F i).coeff := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | @insert a t hat ih =>
    rw [Finset.sum_insert hat, trunc_coeff_add, ih, Finset.sum_insert hat]

private lemma trunc_induction_linear {K X : Type*} [CommRing K] {θ : X → X → Prop} {m : ℕ}
    (p : TruncTrace K X θ m → Prop) (a : TruncTrace K X θ m)
    (h0 : p 0) (hadd : ∀ x y, p x → p y → p (x + y))
    (hsingle : ∀ s c, p (truncSingle s c)) : p a := by
  cases a with
  | mk f =>
    induction f using Finsupp.induction_linear with
    | zero => exact h0
    | add x y hx hy => exact hadd ⟨x⟩ ⟨y⟩ hx hy
    | single s c => exact hsingle s c

private lemma trunc_one_smul {K X : Type*} [CommRing K] {θ : X → X → Prop} {m : ℕ}
    (a : TruncTrace K X θ m) : truncSmul (1 : K) a = a :=
  TruncTrace.eq_iff.mpr (one_smul K a.coeff)

private lemma trunc_mul_smul {K X : Type*} [CommRing K] {θ : X → X → Prop} {m : ℕ}
    (r s : K) (a : TruncTrace K X θ m) :
    truncSmul (r * s) a = truncSmul r (truncSmul s a) :=
  TruncTrace.eq_iff.mpr (mul_smul r s a.coeff)

private lemma trunc_smul_zero {K X : Type*} [CommRing K] {θ : X → X → Prop} {m : ℕ}
    (r : K) : truncSmul r (0 : TruncTrace K X θ m) = 0 :=
  TruncTrace.eq_iff.mpr (smul_zero r)

private lemma trunc_smul_add {K X : Type*} [CommRing K] {θ : X → X → Prop} {m : ℕ}
    (r : K) (a b : TruncTrace K X θ m) :
    truncSmul r (a + b) = truncSmul r a + truncSmul r b :=
  TruncTrace.eq_iff.mpr (smul_add r a.coeff b.coeff)

private lemma trunc_add_smul {K X : Type*} [CommRing K] {θ : X → X → Prop} {m : ℕ}
    (r s : K) (a : TruncTrace K X θ m) :
    truncSmul (r + s) a = truncSmul r a + truncSmul s a :=
  TruncTrace.eq_iff.mpr (add_smul r s a.coeff)

private lemma trunc_zero_smul {K X : Type*} [CommRing K] {θ : X → X → Prop} {m : ℕ}
    (a : TruncTrace K X θ m) : truncSmul (0 : K) a = 0 :=
  TruncTrace.eq_iff.mpr (zero_smul K a.coeff)

private noncomputable instance instModuleTruncTrace
    {K X : Type*} [CommRing K] {θ : X → X → Prop} {m : ℕ} :
    Module K (TruncTrace K X θ m) where
  smul := truncSmul
  one_smul := trunc_one_smul
  mul_smul := trunc_mul_smul
  smul_zero := trunc_smul_zero
  smul_add := trunc_smul_add
  add_smul := trunc_add_smul
  zero_smul := trunc_zero_smul

private lemma trunc_coeff_smul {K X : Type*} [CommRing K] {θ : X → X → Prop} {m : ℕ}
    (r : K) (a : TruncTrace K X θ m) : (r • a).coeff = r • a.coeff := rfl

private noncomputable def truncOne {K X : Type*} [CommRing K] {θ : X → X → Prop} {m : ℕ} :
    TruncTrace K X θ m :=
  truncSingle ⟨1, Nat.zero_le m⟩ 1

private noncomputable def truncMul {K X : Type*} [CommRing K] {θ : X → X → Prop} {m : ℕ}
    (a b : TruncTrace K X θ m) : TruncTrace K X θ m :=
  ⟨a.coeff.sum fun s c₁ => b.coeff.sum fun t c₂ =>
    if h : (s.val * t.val).length ≤ m then
      Finsupp.single ⟨s.val * t.val, h⟩ (c₁ * c₂)
    else 0⟩

private lemma truncMul_single_single {K X : Type*} [CommRing K] {θ : X → X → Prop} {m : ℕ}
    (s t : TruncIdx X θ m) (c₁ c₂ : K) :
    truncMul (truncSingle s c₁) (truncSingle t c₂) =
      if h : (s.val * t.val).length ≤ m then
        truncSingle ⟨s.val * t.val, h⟩ (c₁ * c₂)
      else 0 := by
  apply TruncTrace.eq_iff.mpr
  dsimp only [truncMul, truncSingle]
  rw [Finsupp.sum_single_index, Finsupp.sum_single_index]
  · split_ifs <;> rfl
  · split_ifs <;> simp
  · rw [Finsupp.sum]
    refine Finset.sum_eq_zero fun _ _ => ?_
    split_ifs <;> simp

private lemma truncMul_zero_left {K X : Type*} [CommRing K] {θ : X → X → Prop} {m : ℕ}
    (b : TruncTrace K X θ m) : truncMul 0 b = 0 :=
  TruncTrace.eq_iff.mpr (by simp [truncMul, trunc_coeff_zero])

private lemma truncMul_zero_right {K X : Type*} [CommRing K] {θ : X → X → Prop} {m : ℕ}
    (a : TruncTrace K X θ m) : truncMul a 0 = 0 :=
  TruncTrace.eq_iff.mpr (by simp [truncMul, trunc_coeff_zero])

private lemma truncMul_add_left {K X : Type*} [CommRing K] {θ : X → X → Prop} {m : ℕ}
    (a₁ a₂ b : TruncTrace K X θ m) :
    truncMul (a₁ + a₂) b = truncMul a₁ b + truncMul a₂ b := by
  apply TruncTrace.eq_iff.mpr
  dsimp only [truncMul, trunc_coeff_add]
  refine Finsupp.sum_add_index' (fun s => ?_) (fun s c₁ c₂ => ?_)
  · rw [Finsupp.sum]
    refine Finset.sum_eq_zero fun t _ => ?_
    split_ifs <;> simp
  · rw [← Finsupp.sum_add]
    refine Finsupp.sum_congr fun t d => ?_
    split_ifs <;> simp [add_mul, Finsupp.single_add]

private lemma truncMul_add_right {K X : Type*} [CommRing K] {θ : X → X → Prop} {m : ℕ}
    (a b₁ b₂ : TruncTrace K X θ m) :
    truncMul a (b₁ + b₂) = truncMul a b₁ + truncMul a b₂ := by
  apply TruncTrace.eq_iff.mpr
  dsimp only [truncMul, trunc_coeff_add]
  rw [← Finsupp.sum_add]
  refine Finsupp.sum_congr fun s c => ?_
  refine Finsupp.sum_add_index' (fun t => ?_) (fun t d₁ d₂ => ?_)
  · split_ifs <;> simp
  · split_ifs <;> simp [mul_add, Finsupp.single_add]

private lemma truncMul_smul_left {K X : Type*} [CommRing K] {θ : X → X → Prop} {m : ℕ}
    (r : K) (a b : TruncTrace K X θ m) :
    truncMul (r • a) b = r • truncMul a b := by
  apply TruncTrace.eq_iff.mpr
  dsimp only [truncMul, trunc_coeff_smul]
  rw [Finsupp.sum_smul_index', Finsupp.smul_sum]
  · refine Finsupp.sum_congr fun s c => ?_
    rw [Finsupp.smul_sum]
    refine Finsupp.sum_congr fun t d => ?_
    split_ifs
    · simp only [Finsupp.smul_single, smul_eq_mul, mul_assoc]
    · simp
  · intro s
    rw [Finsupp.sum]
    refine Finset.sum_eq_zero fun t _ => ?_
    split_ifs <;> simp

private lemma truncMul_smul_right {K X : Type*} [CommRing K] {θ : X → X → Prop} {m : ℕ}
    (r : K) (a b : TruncTrace K X θ m) :
    truncMul a (r • b) = r • truncMul a b := by
  apply TruncTrace.eq_iff.mpr
  dsimp only [truncMul, trunc_coeff_smul]
  rw [Finsupp.smul_sum]
  refine Finsupp.sum_congr fun s c => ?_
  rw [Finsupp.sum_smul_index', Finsupp.smul_sum]
  · refine Finsupp.sum_congr fun t d => ?_
    split_ifs
    · simp only [Finsupp.smul_single, smul_eq_mul]
      congr 1; ring
    · simp
  · intro t
    split_ifs <;> simp

private lemma truncMul_assoc {K X : Type*} [CommRing K] {θ : X → X → Prop} {m : ℕ}
    (a b c : TruncTrace K X θ m) :
    truncMul (truncMul a b) c = truncMul a (truncMul b c) := by
  refine trunc_induction_linear
    (fun x => truncMul (truncMul x b) c = truncMul x (truncMul b c)) a ?_ ?_ ?_
  · simp [truncMul_zero_left]
  · intro a₁ a₂ h₁ h₂; simp [truncMul_add_left, h₁, h₂]
  · intro s c₁
    refine trunc_induction_linear
      (fun y => truncMul (truncMul (truncSingle s c₁) y) c =
        truncMul (truncSingle s c₁) (truncMul y c)) b ?_ ?_ ?_
    · simp [truncMul_zero_left, truncMul_zero_right]
    · intro b₁ b₂ h₁ h₂; simp [truncMul_add_left, truncMul_add_right, h₁, h₂]
    · intro t c₂
      refine trunc_induction_linear
        (fun z => truncMul (truncMul (truncSingle s c₁) (truncSingle t c₂)) z =
          truncMul (truncSingle s c₁) (truncMul (truncSingle t c₂) z)) c ?_ ?_ ?_
      · simp [truncMul_zero_right]
      · intro d₁ d₂ h₁ h₂; simp [truncMul_add_right, h₁, h₂]
      · intro u c₃
        rw [truncMul_single_single, truncMul_single_single]
        by_cases htot : s.val.length + t.val.length + u.val.length ≤ m
        · have hst : (s.val * t.val).length ≤ m := by
            rw [TraceMonoid.length_mul]; omega
          have htu : (t.val * u.val).length ≤ m := by
            rw [TraceMonoid.length_mul]; omega
          have hstu1 : (s.val * t.val * u.val).length ≤ m := by
            rw [TraceMonoid.length_mul, TraceMonoid.length_mul]; exact htot
          have hstu2 : (s.val * (t.val * u.val)).length ≤ m := by
            rw [← mul_assoc]; exact hstu1
          rw [dif_pos hst, dif_pos htu, truncMul_single_single, truncMul_single_single,
            dif_pos hstu1, dif_pos hstu2]
          simp only [mul_assoc]
        · have hlhs : truncMul
              (if h : (s.val * t.val).length ≤ m then
                truncSingle ⟨s.val * t.val, h⟩ (c₁ * c₂) else 0)
              (truncSingle u c₃) = 0 := by
            split_ifs with hst
            · rw [truncMul_single_single]
              have hnot : ¬ (s.val * t.val * u.val).length ≤ m := by
                rw [TraceMonoid.length_mul, TraceMonoid.length_mul]; exact htot
              rw [dif_neg hnot]
            · exact truncMul_zero_left _
          have hrhs : truncMul (truncSingle s c₁)
              (if h : (t.val * u.val).length ≤ m then
                truncSingle ⟨t.val * u.val, h⟩ (c₂ * c₃) else 0) = 0 := by
            split_ifs with htu
            · rw [truncMul_single_single]
              have hnot : ¬ (s.val * (t.val * u.val)).length ≤ m := by
                rw [TraceMonoid.length_mul, TraceMonoid.length_mul]; omega
              rw [dif_neg hnot]
            · exact truncMul_zero_right _
          rw [hlhs, hrhs]

private lemma truncMul_one_left {K X : Type*} [CommRing K] {θ : X → X → Prop} {m : ℕ}
    (a : TruncTrace K X θ m) : truncMul truncOne a = a := by
  refine trunc_induction_linear (fun x => truncMul truncOne x = x) a ?_ ?_ ?_
  · exact truncMul_zero_right _
  · intro x y hx hy; rw [truncMul_add_right, hx, hy]
  · intro s c
    dsimp only [truncOne]
    rw [truncMul_single_single]
    have h1 : ((1 : TraceMonoid X θ) * s.val).length ≤ m := by
      rw [one_mul]; exact s.property
    rw [dif_pos h1]
    simp [one_mul]

private lemma truncMul_one_right {K X : Type*} [CommRing K] {θ : X → X → Prop} {m : ℕ}
    (a : TruncTrace K X θ m) : truncMul a truncOne = a := by
  refine trunc_induction_linear (fun x => truncMul x truncOne = x) a ?_ ?_ ?_
  · exact truncMul_zero_left _
  · intro x y hx hy; rw [truncMul_add_left, hx, hy]
  · intro s c
    dsimp only [truncOne]
    rw [truncMul_single_single]
    have h1 : (s.val * (1 : TraceMonoid X θ)).length ≤ m := by
      rw [mul_one]; exact s.property
    rw [dif_pos h1]
    simp [mul_one]

private noncomputable instance instRingTruncTrace
    {K X : Type*} [CommRing K] {θ : X → X → Prop} {m : ℕ} :
    Ring (TruncTrace K X θ m) where
  one := truncOne
  mul := truncMul
  mul_assoc := truncMul_assoc
  one_mul := truncMul_one_left
  mul_one := truncMul_one_right
  left_distrib := truncMul_add_right
  right_distrib := truncMul_add_left
  zero_mul := truncMul_zero_left
  mul_zero := truncMul_zero_right

private noncomputable instance instAlgebraTruncTrace
    {K X : Type*} [CommRing K] {θ : X → X → Prop} {m : ℕ} :
    Algebra K (TruncTrace K X θ m) :=
  Algebra.ofModule truncMul_smul_left truncMul_smul_right

private def degGe {K X : Type*} [CommRing K] {θ : X → X → Prop} {m : ℕ}
    (k : ℕ) (a : TruncTrace K X θ m) : Prop :=
  ∀ s : TruncIdx X θ m, s.val.length < k → a.coeff s = 0

private lemma degGe_add {K X : Type*} [CommRing K] {θ : X → X → Prop} {m : ℕ}
    {k : ℕ} {a b : TruncTrace K X θ m} (ha : degGe k a) (hb : degGe k b) :
    degGe k (a + b) := by
  intro s hs
  rw [trunc_coeff_add, Finsupp.add_apply, ha s hs, hb s hs, add_zero]

private lemma degGe_mul {K X : Type*} [CommRing K] {θ : X → X → Prop} {m : ℕ}
    {k l : ℕ} {a b : TruncTrace K X θ m} (ha : degGe k a) (hb : degGe l b) :
    degGe (k + l) (a * b) := by
  classical
  intro u hu
  change (truncMul a b).coeff u = 0
  dsimp only [truncMul]
  rw [Finsupp.sum_apply, Finsupp.sum]
  refine Finset.sum_eq_zero fun s _ => ?_
  rw [Finsupp.sum_apply, Finsupp.sum]
  refine Finset.sum_eq_zero fun t _ => ?_
  split_ifs with hlen
  · rw [Finsupp.single_apply]
    split_ifs with hsu
    · have hlt : s.val.length < k ∨ t.val.length < l := by
        have hu_eq : u.val = s.val * t.val := congrArg Subtype.val hsu.symm
        have hlen_eq : u.val.length = s.val.length + t.val.length := by
          rw [hu_eq, TraceMonoid.length_mul]
        omega
      rcases hlt with hsk | htl
      · rw [ha s hsk, zero_mul]
      · rw [hb t htl, mul_zero]
    · rfl
  · rfl

private lemma eq_zero_of_degGe_succ {K X : Type*} [CommRing K] {θ : X → X → Prop} {m : ℕ}
    {a : TruncTrace K X θ m} (ha : degGe (m + 1) a) : a = 0 :=
  TruncTrace.ext fun s => ha s (Nat.lt_succ_of_le s.property)

private noncomputable def truncGen {K X : Type*} [CommRing K] {θ : X → X → Prop} {m : ℕ}
    (i : X) : TruncTrace K X θ m :=
  if h : 1 ≤ m then truncSingle ⟨TraceMonoid.mk [i], h⟩ 1 else 0

private lemma degGe_one_truncGen {K X : Type*} [CommRing K] {θ : X → X → Prop} {m : ℕ}
    (i : X) : degGe (K := K) (θ := θ) (m := m) 1 (truncGen i) := by
  classical
  intro s hs
  unfold truncGen
  split_ifs with hm
  · dsimp only [truncSingle]
    rw [Finsupp.single_apply, if_neg]
    intro heq
    have hlen : (TraceMonoid.mk (θ := θ) [i]).length = s.val.length :=
      congrArg (fun x : TruncIdx X θ m => x.val.length) heq
    rw [TraceMonoid.length_mk] at hlen
    simp at hlen
    omega
  · rfl

private lemma truncGen_pow_succ_eq_zero {K X : Type*} [CommRing K] {θ : X → X → Prop} {m : ℕ}
    (i : X) : (truncGen (K := K) (θ := θ) (m := m) i) ^ (m + 1) = 0 := by
  have hdeg : ∀ k : ℕ, degGe k ((truncGen (K := K) (θ := θ) (m := m) i) ^ k) := by
    intro k
    induction k with
    | zero => intro s hs; omega
    | succ k ih =>
      rw [pow_succ', show k + 1 = 1 + k by omega]
      exact degGe_mul (degGe_one_truncGen i) ih
  exact eq_zero_of_degGe_succ (hdeg (m + 1))

private lemma truncGen_comm {K X : Type*} [CommRing K] {θ : X → X → Prop} {m : ℕ}
    {i j : X} (h : θ i j) :
    truncGen (K := K) (θ := θ) (m := m) i * truncGen j = truncGen j * truncGen i := by
  unfold truncGen
  split_ifs with hm
  · change truncMul (truncSingle _ 1) (truncSingle _ 1) =
      truncMul (truncSingle _ 1) (truncSingle _ 1)
    rw [truncMul_single_single, truncMul_single_single]
    have htrace : TraceMonoid.mk (θ := θ) [i] * TraceMonoid.mk [j] =
        TraceMonoid.mk [j] * TraceMonoid.mk [i] := by
      rw [TraceMonoid.mk_mul, TraceMonoid.mk_mul]
      exact Quotient.sound (Relation.EqvGen.rel _ _ (TraceStep.swap [] [] i j (Or.inl h)))
    simp only [htrace]
  · simp

private lemma geom_left_inv {R : Type*} [Ring R] (x : R) (k : ℕ) :
    (1 - x) * ∑ j ∈ Finset.range k, x ^ j = 1 - x ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih, sub_mul, one_mul, ← pow_succ']
    abel

private lemma geom_right_inv {R : Type*} [Ring R] (x : R) (k : ℕ) :
    (∑ j ∈ Finset.range k, x ^ j) * (1 - x) = 1 - x ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, add_mul, ih, mul_sub, mul_one, ← pow_succ]
    abel

private lemma truncGenUnit_val_inv {K X : Type*} [CommRing K] {θ : X → X → Prop} {m : ℕ}
    (i : X) :
    (1 + truncGen (K := K) (θ := θ) (m := m) i) *
      ∑ k ∈ Finset.range (m + 1), (-truncGen i) ^ k = 1 := by
  have hpow : (-truncGen (K := K) (θ := θ) (m := m) i) ^ (m + 1) = 0 := by
    rw [neg_pow, truncGen_pow_succ_eq_zero, mul_zero]
  have h := geom_left_inv (-truncGen (K := K) (θ := θ) (m := m) i) (m + 1)
  rw [sub_neg_eq_add, hpow, sub_zero] at h
  exact h

private lemma truncGenUnit_inv_val {K X : Type*} [CommRing K] {θ : X → X → Prop} {m : ℕ}
    (i : X) :
    (∑ k ∈ Finset.range (m + 1), (-truncGen (K := K) (θ := θ) (m := m) i) ^ k) *
      (1 + truncGen i) = 1 := by
  have hpow : (-truncGen (K := K) (θ := θ) (m := m) i) ^ (m + 1) = 0 := by
    rw [neg_pow, truncGen_pow_succ_eq_zero, mul_zero]
  have h := geom_right_inv (-truncGen (K := K) (θ := θ) (m := m) i) (m + 1)
  rw [sub_neg_eq_add, hpow, sub_zero] at h
  exact h

private noncomputable def truncGenUnit {K X : Type*} [CommRing K] {θ : X → X → Prop} {m : ℕ}
    (i : X) : (TruncTrace K X θ m)ˣ where
  val := 1 + truncGen i
  inv := ∑ k ∈ Finset.range (m + 1), (-truncGen i) ^ k
  val_inv := truncGenUnit_val_inv i
  inv_val := truncGenUnit_inv_val i

private lemma commRelSubgroup_le_ker_magnus (K : Type*) [CommRing K] {X : Type*}
    (θ : X → X → Prop) (m : ℕ) :
    commRelSubgroup θ ≤
      (FreeGroup.lift (truncGenUnit (K := K) (θ := θ) (m := m))).ker := by
  refine Subgroup.normalClosure_le_normal ?_
  rintro _ ⟨i, j, hij, rfl⟩
  rw [SetLike.mem_coe, MonoidHom.mem_ker]
  simp only [map_mul, map_inv, FreeGroup.lift_apply_of]
  have hcomm : (truncGenUnit (K := K) (θ := θ) (m := m) i) * truncGenUnit j =
      truncGenUnit j * truncGenUnit i := by
    ext
    change (1 + truncGen i) * (1 + truncGen j) = (1 + truncGen j) * (1 + truncGen i)
    simp only [mul_add, add_mul, mul_one, one_mul, truncGen_comm hij]
    abel
  calc truncGenUnit i * truncGenUnit j * (truncGenUnit i)⁻¹ * (truncGenUnit j)⁻¹
      = (truncGenUnit j * truncGenUnit i) * (truncGenUnit i)⁻¹ * (truncGenUnit j)⁻¹ := by
        rw [hcomm]
    _ = 1 := by group

private noncomputable def magnusGroupHom (K : Type*) [CommRing K] {X : Type*}
    (θ : X → X → Prop) (m : ℕ) :
    FPCGroup X θ →* (TruncTrace K X θ m)ˣ :=
  QuotientGroup.lift (commRelSubgroup θ)
    (FreeGroup.lift (truncGenUnit (K := K) (θ := θ) (m := m)))
    (commRelSubgroup_le_ker_magnus K θ m)

private noncomputable def magnusHom (K : Type*) [CommRing K] {X : Type*}
    (θ : X → X → Prop) (m : ℕ) :
    MonoidAlgebra K (FPCGroup X θ) →ₐ[K] TruncTrace K X θ m :=
  MonoidAlgebra.lift K (TruncTrace K X θ m) (FPCGroup X θ)
    ((Units.coeHom _).comp (magnusGroupHom K θ m))

private lemma magnusHom_of {K X : Type*} [CommRing K] (θ : X → X → Prop) (m : ℕ)
    (g : FPCGroup X θ) :
    magnusHom K θ m (MonoidAlgebra.of K (FPCGroup X θ) g) =
      (magnusGroupHom K θ m g : TruncTrace K X θ m) := by
  simp [magnusHom]

private lemma magnusHom_of_gen {K X : Type*} [CommRing K] (θ : X → X → Prop) (m : ℕ) (i : X) :
    magnusHom K θ m (phi K θ (genSub K i)) = truncGen i := by
  rw [genSub, map_sub, map_one, map_sub, map_one, phi_of, magnusHom_of]
  have hmk : magnusGroupHom K θ m (QuotientGroup.mk (FreeGroup.of i)) =
      truncGenUnit (K := K) (θ := θ) (m := m) i := by
    change QuotientGroup.lift (commRelSubgroup θ)
      (FreeGroup.lift (truncGenUnit (K := K) (θ := θ) (m := m)))
      (commRelSubgroup_le_ker_magnus K θ m) (QuotientGroup.mk (FreeGroup.of i)) = _
    rw [QuotientGroup.lift_mk, FreeGroup.lift_apply_of]
  rw [hmk]
  change (1 + truncGen i) - 1 = truncGen i
  abel

private lemma magnusHom_phi_wordProd {K X : Type*} [CommRing K] (θ : X → X → Prop) (m : ℕ)
    (w : List X) :
    magnusHom K θ m (phi K θ (wordProd K w)) =
      if h : w.length ≤ m then truncSingle ⟨TraceMonoid.mk w, h⟩ 1 else 0 := by
  induction w with
  | nil =>
    simp [wordProd]
    rfl
  | cons i w ih =>
    simp only [wordProd, map_mul, magnusHom_of_gen, ih]
    by_cases hcw : (i :: w).length ≤ m
    · have hm1 : 1 ≤ m := by simp at hcw; omega
      have hw : w.length ≤ m := by simp at hcw; omega
      rw [dif_pos hw, dif_pos hcw]
      unfold truncGen
      rw [dif_pos hm1]
      change truncMul (truncSingle ⟨TraceMonoid.mk [i], hm1⟩ 1)
        (truncSingle ⟨TraceMonoid.mk w, hw⟩ 1) = truncSingle ⟨TraceMonoid.mk (i :: w), hcw⟩ 1
      rw [truncMul_single_single]
      have hmul : (TraceMonoid.mk (θ := θ) [i] * TraceMonoid.mk w).length ≤ m := by
        rw [TraceMonoid.mk_mul, List.singleton_append, TraceMonoid.length_mk]; exact hcw
      rw [dif_pos hmul]
      simp only [mul_one]
      congr 1
    · rw [dif_neg hcw]
      split_ifs with hw
      · unfold truncGen
        split_ifs with hm1
        · change truncMul (truncSingle ⟨TraceMonoid.mk [i], hm1⟩ 1)
            (truncSingle ⟨TraceMonoid.mk w, hw⟩ 1) = 0
          rw [truncMul_single_single]
          have hnot : ¬ (TraceMonoid.mk (θ := θ) [i] * TraceMonoid.mk w).length ≤ m := by
            rw [TraceMonoid.mk_mul, List.singleton_append, TraceMonoid.length_mk]; exact hcw
          rw [dif_neg hnot]
        · exact zero_mul _
      · exact mul_zero _

private lemma constTerm_truncMul {K X : Type*} [CommRing K] {θ : X → X → Prop} {m : ℕ}
    (a b : TruncTrace K X θ m) :
    (a * b).coeff ⟨1, Nat.zero_le m⟩ =
      a.coeff ⟨1, Nat.zero_le m⟩ * b.coeff ⟨1, Nat.zero_le m⟩ := by
  classical
  let idx1 : TruncIdx X θ m := ⟨1, Nat.zero_le m⟩
  change (truncMul a b).coeff idx1 = a.coeff idx1 * b.coeff idx1
  dsimp only [truncMul]
  rw [Finsupp.sum_apply, Finsupp.sum]
  have hzero_row : ∀ s : TruncIdx X θ m, s ≠ idx1 →
      (b.coeff.sum fun t c₂ =>
        if h : (s.val * t.val).length ≤ m then
          Finsupp.single ⟨s.val * t.val, h⟩ (a.coeff s * c₂) else 0) idx1 = 0 := by
    intro s hs
    rw [Finsupp.sum_apply, Finsupp.sum]
    refine Finset.sum_eq_zero fun t _ => ?_
    split_ifs with hlen
    · rw [Finsupp.single_apply, if_neg]
      intro heq
      apply hs
      ext
      have hval : s.val * t.val = 1 := congrArg Subtype.val heq
      have hlen0 : s.val.length + t.val.length = 0 := by
        rw [← TraceMonoid.length_mul, hval, TraceMonoid.length_one]
      exact TraceMonoid.eq_one_of_length_zero (by omega)
    · rfl
  have hzero_col : ∀ t : TruncIdx X θ m, t ≠ idx1 →
      (if h : (idx1.val * t.val).length ≤ m then
        Finsupp.single ⟨idx1.val * t.val, h⟩ (a.coeff idx1 * b.coeff t) else 0) idx1 = 0 := by
    intro t ht
    split_ifs with hlen
    · rw [Finsupp.single_apply, if_neg]
      intro heq
      apply ht
      ext
      have hval : idx1.val * t.val = 1 := congrArg Subtype.val heq
      simpa [idx1] using hval
    · rfl
  by_cases ha : idx1 ∈ a.coeff.support
  · rw [Finset.sum_eq_single idx1 (fun s _ hs => hzero_row s hs) (fun h => (h ha).elim)]
    rw [Finsupp.sum_apply, Finsupp.sum]
    by_cases hb : idx1 ∈ b.coeff.support
    · rw [Finset.sum_eq_single idx1 (fun t _ ht => hzero_col t ht) (fun h => (h hb).elim)]
      have h1 : (idx1.val * idx1.val).length ≤ m := by simp [idx1, TraceMonoid.length_one]
      rw [dif_pos h1, Finsupp.single_apply, if_pos]
      ext; simp [idx1]
    · rw [Finsupp.notMem_support_iff.mp hb, mul_zero]
      exact Finset.sum_eq_zero fun t ht => hzero_col t (fun h => hb (h ▸ ht))
  · rw [Finsupp.notMem_support_iff.mp ha, zero_mul]
    exact Finset.sum_eq_zero fun s hs => hzero_row s (fun h => ha (h ▸ hs))

private lemma constTerm_magnusHom {K X : Type*} [CommRing K] (θ : X → X → Prop) (m : ℕ)
    (x : MonoidAlgebra K (FPCGroup X θ)) :
    (magnusHom K θ m x).coeff ⟨1, Nat.zero_le m⟩ = aug K (FPCGroup X θ) x := by
  let idx1 : TruncIdx X θ m := ⟨1, Nat.zero_le m⟩
  have hgroup : ∀ g : FPCGroup X θ,
      ((magnusGroupHom K θ m g : TruncTrace K X θ m)).coeff idx1 = 1 := by
    intro g
    refine QuotientGroup.induction_on g fun fg => ?_
    change ((FreeGroup.lift (truncGenUnit (K := K) (θ := θ) (m := m)) fg :
      TruncTrace K X θ m)).coeff idx1 = 1
    refine FreeGroup.induction_on fg ?_ ?_ ?_ ?_
    · change (truncOne : TruncTrace K X θ m).coeff idx1 = 1
      simp [truncOne, truncSingle, idx1]
    · intro i
      have hof : FreeGroup.lift (truncGenUnit (K := K) (θ := θ) (m := m)) (FreeGroup.of i) =
          truncGenUnit i := FreeGroup.lift_apply_of
      rw [hof]
      change ((1 : TruncTrace K X θ m) + truncGen i).coeff idx1 = 1
      rw [trunc_coeff_add, Finsupp.add_apply]
      have h0 : (truncGen (K := K) (θ := θ) (m := m) i).coeff idx1 = 0 :=
        degGe_one_truncGen i idx1 (by simp [idx1, TraceMonoid.length_one])
      have h1 : (1 : TruncTrace K X θ m).coeff idx1 = 1 := by
        change (truncOne : TruncTrace K X θ m).coeff idx1 = 1
        simp [truncOne, truncSingle, idx1]
      rw [h1, h0, add_zero]
    · intro i ih
      let ui : (TruncTrace K X θ m)ˣ :=
        FreeGroup.lift (truncGenUnit (K := K) (θ := θ) (m := m)) (FreeGroup.of i)
      have hmul : (((ui : TruncTrace K X θ m) * ((ui⁻¹ : (TruncTrace K X θ m)ˣ) :
          TruncTrace K X θ m))).coeff idx1 = 1 := by
        rw [Units.mul_inv]
        change (truncOne : TruncTrace K X θ m).coeff idx1 = 1
        simp [truncOne, truncSingle, idx1]
      rw [constTerm_truncMul, ih, one_mul] at hmul
      simpa [ui, map_inv] using hmul
    · intro u v ihu ihv
      simp only [map_mul, Units.val_mul]
      rw [constTerm_truncMul, ihu, ihv, mul_one]
  refine MonoidAlgebra.induction_linear x ?_ ?_ ?_
  · simp [trunc_coeff_zero]
  · intro x y hx hy
    rw [map_add, map_add, trunc_coeff_add, Finsupp.add_apply, hx, hy]
  · intro g a
    have hs : MonoidAlgebra.single g a = a • MonoidAlgebra.of K (FPCGroup X θ) g := by
      rw [MonoidAlgebra.of_apply, MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
    rw [hs, map_smul, map_smul, aug_of, smul_eq_mul, mul_one,
      trunc_coeff_smul, Finsupp.smul_apply, smul_eq_mul, magnusHom_of, hgroup g, mul_one]

private lemma degGe_magnusHom_augIdeal_pow {K X : Type*} [CommRing K]
    (θ : X → X → Prop) (m : ℕ) (k : ℕ) :
    ∀ x ∈ (augIdeal K θ) ^ k, degGe k (magnusHom K θ m x) := by
  induction k with
  | zero =>
    intro x _ s hs
    omega
  | succ k ih =>
    intro x hx
    rw [pow_succ'] at hx
    refine Submodule.mul_induction_on hx ?_ ?_
    · intro a ha b hb
      rw [map_mul, show k + 1 = 1 + k by omega]
      refine degGe_mul ?_ (ih b hb)
      intro s hs
      have hs1 : s = ⟨1, Nat.zero_le m⟩ := by
        ext
        exact TraceMonoid.eq_one_of_length_zero (by omega)
      rw [hs1, constTerm_magnusHom]
      exact ha
    · intro y₁ y₂ h1 h2
      rw [map_add]
      exact degGe_add h1 h2

private lemma forward_dir {X K : Type*} [DecidableEq X] [CommRing K]
    (θ : X → X → Prop) (n : ℕ) (hn : 1 ≤ n) (f : MonoidAlgebra K (FreeGroup X))
    (hmem : phi K θ f ∈ (augIdeal K θ) ^ n) :
    ∀ w : List X, w.length ≤ n - 1 →
      aug K (FPCGroup X θ) (phi K θ (∑ ω ∈ traceClass θ w, foxDerivWord ω f)) = 0 := by
  classical
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hμ0 : magnusHom K θ m (phi K θ f) = 0 :=
    eq_zero_of_degGe_succ (degGe_magnusHom_augIdeal_pow θ m (m + 1) _ hmem)
  intro w hw
  have hwm : w.length ≤ m := by omega
  let S := elemGenerators f
  rw [aug_phi, map_sum]
  by_cases hwS : ∀ a ∈ w, a ∈ S
  · have hT := fox_taylor f (Finset.Subset.refl S) (m + 1)
    have hcoeff : (magnusHom K θ m (phi K θ f)).coeff ⟨TraceMonoid.mk w, hwm⟩ =
        ∑ ω ∈ traceClass θ w, aug K (FreeGroup X) (foxDerivWord ω f) := by
      conv_lhs => rw [hT]
      simp only [map_add, map_sum, map_smul, map_mul, magnusHom_phi_wordProd]
      have hrem : ∑ ω ∈ wordsOfLen S (m + 1),
          magnusHom K θ m (phi K θ (foxDerivWord ω f)) *
            (if h : ω.length ≤ m then
              truncSingle (θ := θ) ⟨TraceMonoid.mk (θ := θ) ω, h⟩ (1 : K) else 0) = 0 := by
        refine Finset.sum_eq_zero fun ω hω => ?_
        have hlen : ω.length = m + 1 := (mem_wordsOfLen.mp hω).1
        have hnot : ¬ ω.length ≤ m := by omega
        rw [dif_neg hnot, mul_zero]
      rw [hrem, add_zero, trunc_coeff_finset_sum]
      have hsum_eval :
          (∑ k ∈ Finset.range (m + 1),
            (∑ ω ∈ wordsOfLen S k,
              aug K (FreeGroup X) (foxDerivWord ω f) •
                (if h : ω.length ≤ m then
                  truncSingle (θ := θ) ⟨TraceMonoid.mk (θ := θ) ω, h⟩ (1 : K) else 0)).coeff)
            ⟨TraceMonoid.mk w, hwm⟩ =
          ∑ k ∈ Finset.range (m + 1),
            ∑ ω ∈ wordsOfLen S k,
              if TraceEquiv θ w ω then aug K (FreeGroup X) (foxDerivWord ω f) else 0 := by
        simp only [Finsupp.coe_finsetSum, Finset.sum_apply]
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [Finset.mem_range] at hk
        rw [trunc_coeff_finset_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
        refine Finset.sum_congr rfl fun ω hω => ?_
        have hωlen : ω.length ≤ m := by
          have := (mem_wordsOfLen.mp hω).1; omega
        rw [dif_pos hωlen, trunc_coeff_smul, Finsupp.smul_apply, smul_eq_mul]
        dsimp only [truncSingle]
        rw [Finsupp.single_apply]
        have heq_iff : (⟨TraceMonoid.mk (θ := θ) ω, hωlen⟩ : TruncIdx X θ m) =
            ⟨TraceMonoid.mk w, hwm⟩ ↔ TraceEquiv θ w ω := by
          constructor
          · intro h
            exact Relation.EqvGen.symm _ _ (TraceMonoid.mk_eq_mk.mp (congrArg Subtype.val h))
          · intro h
            exact Subtype.ext (TraceMonoid.mk_eq_mk.mpr (Relation.EqvGen.symm _ _ h))
        by_cases htw : TraceEquiv θ w ω
        · rw [if_pos (heq_iff.mpr htw), if_pos htw, mul_one]
        · rw [if_neg (mt heq_iff.mp htw), if_neg htw, mul_zero]
      rw [hsum_eval, Finset.sum_eq_single w.length]
      · rw [← Finset.sum_filter]
        have hfilt : (wordsOfLen S w.length).filter (TraceEquiv θ w) = traceClass θ w := by
          ext ω
          rw [Finset.mem_filter, mem_traceClass_iff]
          constructor
          · exact fun h => h.2
          · intro h
            refine ⟨?_, h⟩
            rw [mem_wordsOfLen]
            have hperm := traceEquiv_perm h
            exact ⟨hperm.length_eq.symm, fun a ha => hwS a (hperm.symm.subset ha)⟩
        rw [hfilt]
      · intro k _ hkw
        refine Finset.sum_eq_zero fun ω hω => ?_
        rw [if_neg]
        intro htw
        exact hkw ((mem_wordsOfLen.mp hω).1.symm.trans (traceEquiv_length htw).symm)
      · intro h; exact (h (Finset.mem_range.mpr (Nat.lt_succ_of_le hwm))).elim
    rw [← hcoeff, hμ0, trunc_coeff_zero, Finsupp.zero_apply]
  · refine Finset.sum_eq_zero fun ω hω => ?_
    have hnot : ∃ a ∈ w, a ∉ S := by
      by_contra hall
      exact hwS fun a ha => by_contra fun haS => hall ⟨a, ha, haS⟩
    rcases hnot with ⟨a, haw, haS⟩
    have hperm := traceEquiv_perm ((mem_traceClass_iff θ w ω).mp hω)
    have h0 : foxDerivWord ω f = 0 :=
      foxDerivWord_eq_zero_of_not_mem (Finset.Subset.refl S) ⟨a, hperm.subset haw, haS⟩
    rw [h0, map_zero]

private lemma main_solution :
    ∀ (X : Type) [DecidableEq X] (θ : X → X → Prop) (K : Type) [CommRing K]
      (n : ℕ), 1 ≤ n →
      ∀ f : MonoidAlgebra K (FreeGroup X),
        phi K θ f ∈ (augIdeal K θ) ^ n ↔
          ∀ w : List X, w.length ≤ n - 1 →
            aug K (FPCGroup X θ)
              (phi K θ (∑ ω ∈ traceClass θ w, foxDerivWord ω f)) = 0 := by
  intro X _ θ K _ n hn f
  exact ⟨forward_dir θ n hn f, backward_dir θ n hn f⟩

end MO335093Proof

theorem OMA.solution : type_of% @OMA.S_mo_335093.main :=
  MO335093Proof.main_solution
