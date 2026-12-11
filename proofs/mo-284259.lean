-- Upstream: statements/mo-284259.lean (declaration OMA.S_mo_284259.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_284259
import Mathlib

open OMA.S_mo_284259

namespace SB284259

lemma sf {K : Type*} [AddCommMonoid K] : ∀ {n : Nat} (f : Fin n → K), sumFin f = ∑ i, f i
  | 0, f => by simp [sumFin]
  | n + 1, f => by rw [sumFin, sf, Fin.sum_univ_castSucc]

lemma b1 : ∀ a : Bool, signMul true a = a := by decide
lemma b2 : ∀ a b c : Bool, signMul (signMul a b) c = signMul a (signMul b c) := by decide
lemma b3 : ∀ a b c : Bool, signMul (signMul a b) (signMul b c) = signMul a c := by decide
lemma b4 : ∀ a : Bool, signMul a a = true := by decide
lemma b5 : ∀ a b c : Bool, signMul a (signMul b c) = true → b = signMul a c := by decide
lemma b6 : ∀ a b c : Bool, signMul a b = signMul c (signMul (signMul a c) b) := by decide
lemma b8 : ∀ ρ h τ : Bool, signMul h τ = ρ ∨ signMul h τ = signMul false ρ := by decide
lemma b10 : ∀ a h σ : Bool, signMul h (signMul a σ) = signMul (signMul a h) σ := by decide
lemma b9 : ∀ h τ : Bool, signMul h (signMul h τ) = τ := by decide

variable {n : Nat}

def app {adj : Fin n → Fin n → Bool} : {i j k : Fin n} → Walk adj i j → Walk adj j k → Walk adj i k
  | _, _, _, Walk.nil _, w => w
  | _, _, _, Walk.cons h v, w => Walk.cons h (app v w)

lemma hol_app {adj : Fin n → Fin n → Bool} (sign : Fin n → Fin n → Bool) :
    ∀ {i j k : Fin n} (v : Walk adj i j) (w : Walk adj j k),
      walkHolonomy sign (app v w) = signMul (walkHolonomy sign v) (walkHolonomy sign w)
  | _, _, _, Walk.nil _, w => (b1 _).symm
  | _, _, _, Walk.cons h v, w => by
    show signMul _ (walkHolonomy sign (app v w)) = signMul (signMul _ (walkHolonomy sign v)) _
    rw [hol_app sign v w, b2]

def rev (A : FlatAtlas n) : {i j : Fin n} → Walk A.adj i j → Walk A.adj j i
  | _, _, Walk.nil i => Walk.nil i
  | _, _, Walk.cons h w => app (rev A w) (Walk.cons (A.adj_symm _ _ h) (Walk.nil _))

lemma hol_rev (A : FlatAtlas n) : ∀ {i j : Fin n} (w : Walk A.adj i j),
    walkHolonomy A.sign (rev A w) = walkHolonomy A.sign w
  | _, _, Walk.nil _ => rfl
  | _, _, Walk.cons h w => by
    show walkHolonomy A.sign (app (rev A w) _) = signMul _ (walkHolonomy A.sign w)
    rw [hol_app, hol_rev A w]
    show signMul _ (signMul (A.sign _ _) true) = _
    rw [A.sign_symm _ _ h]
    revert h; generalize walkHolonomy A.sign w = x; generalize A.sign _ _ = y; intro _
    revert x y; decide

lemma hol_cob (A : FlatAtlas n) (s : Fin n → Bool)
    (hs : ∀ i j, A.adj i j = true → A.sign i j = signMul (s i) (s j)) :
    ∀ {i j : Fin n} (w : Walk A.adj i j), walkHolonomy A.sign w = signMul (s i) (s j)
  | _, _, Walk.nil _ => (b4 _).symm
  | _, _, Walk.cons h w => by
    show signMul _ (walkHolonomy A.sign w) = _
    rw [hol_cob A s hs w, hs _ _ h, b3]

lemma loops_cob (A : FlatAtlas n) (h : AllLoopsTrivial A) : IsCoboundary A := by
  refine ⟨fun i => walkHolonomy A.sign (A.connected i), fun i j hij => ?_⟩
  have := h A.base (app (A.connected i) (Walk.cons hij (rev A (A.connected j))))
  rw [hol_app] at this
  change signMul _ (signMul (A.sign i j) (walkHolonomy A.sign (rev A (A.connected j)))) = true at this
  rw [hol_rev] at this
  exact b5 _ _ _ this

lemma cob_loops (A : FlatAtlas n) (h : IsCoboundary A) : AllLoopsTrivial A := by
  obtain ⟨s, hs⟩ := h
  intro i w
  rw [hol_cob A s hs w, b4]

variable {K : Type*} [CommRing K]

lemma sv_mul (a b : Bool) : (signVal (signMul a b) : K) = signVal a * signVal b := by
  cases a <;> cases b <;> simp [signVal, signMul]

lemma sv_sq (a : Bool) : (signVal a : K) * signVal a = 1 := by
  cases a <;> simp [signVal]

lemma sv_ne (h : (1 : K) ≠ 0) (b : Bool) : (signVal b : K) ≠ 0 := by
  cases b <;> simp [signVal, h]

lemma sec_walk (A : FlatAtlas n) (v : Fin n → K) (hv : IsGlobalSection A v) :
    ∀ {i k : Fin n} (w : Walk A.adj i k), v k = signVal (walkHolonomy A.sign w) * v i
  | _, _, Walk.nil _ => by simp [walkHolonomy, signVal]
  | _, _, Walk.cons h w => by
    show _ = signVal (signMul _ (walkHolonomy A.sign w)) * _
    rw [sec_walk A v hv w, hv _ _ h, sv_mul]; ring

lemma sec_loops (A : FlatAtlas n) (twoInv : K) (h2 : (2 : K) * twoInv = 1)
    (v : Fin n → K) (hv : IsGlobalSection A v) (i₀ : Fin n) (hi : v i₀ ≠ 0) :
    AllLoopsTrivial A := by
  intro i w
  have hvi : v i ≠ 0 := by
    intro h0
    have e := sec_walk A v hv (app (rev A (A.connected i)) (A.connected i₀))
    rw [h0, mul_zero] at e
    exact hi e
  have e := sec_walk A v hv w
  cases hb : walkHolonomy A.sign w
  · rw [hb] at e
    simp only [signVal] at e
    apply absurd _ hvi
    have : (2 : K) * v i = 0 := by linear_combination e
    linear_combination twoInv * this - v i * h2
  · rfl

lemma B0_congr (A : FlatAtlas n) {f g : Fin n → K} (hf : InTwistedB0 A K f)
    (h : ∀ x, f x = g x) : InTwistedB0 A K g := by
  rw [show g = f from funext fun x => (h x).symm]; exact hf

lemma B0_sum (A : FlatAtlas n) {ι : Type*} (s : Finset ι) (F : ι → Fin n → K)
    (h : ∀ i ∈ s, InTwistedB0 A K (F i)) : InTwistedB0 A K (fun x => ∑ i ∈ s, F i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact B0_congr A InTwistedB0.zero (fun x => by simp)
  | insert a s ha ih =>
    refine B0_congr A (InTwistedB0.add (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))) (fun x => ?_)
    rw [Finset.sum_insert ha]

lemma B0_walk (A : FlatAtlas n) :
    ∀ {i k : Fin n} (w : Walk A.adj i k),
      InTwistedB0 A K (fun x => basisVec k x - signVal (walkHolonomy A.sign w) * basisVec i x)
  | _, _, Walk.nil _ => B0_congr A InTwistedB0.zero (fun x => by simp [walkHolonomy, signVal])
  | _, _, Walk.cons (i := i) (j := j) h w => by
    refine B0_congr A (InTwistedB0.add (B0_walk A w)
      (InTwistedB0.smul (signVal (walkHolonomy A.sign w)) (InTwistedB0.edge i j h))) (fun x => ?_)
    show _ = _ - signVal (signMul _ (walkHolonomy A.sign w)) * _
    rw [sv_mul]; ring

lemma basis_sum (f : Fin n → K) (x : Fin n) : ∑ k, f k * basisVec k x = f x := by
  simp [basisVec, mul_ite]

lemma all_B0 (A : FlatAtlas n) (twoInv : K) (h2 : (2 : K) * twoInv = 1) (hn : ¬ IsCoboundary A)
    (f : Fin n → K) : InTwistedB0 A K f := by
  have hl : ¬ AllLoopsTrivial A := fun h => hn (loops_cob A h)
  simp only [AllLoopsTrivial, not_forall] at hl
  obtain ⟨i, w, hw⟩ := hl
  have hf : walkHolonomy A.sign w = false := by simpa using hw
  have hi : InTwistedB0 A K (basisVec i) := by
    refine B0_congr A (InTwistedB0.smul twoInv (B0_walk A w)) (fun x => ?_)
    rw [hf]; simp only [signVal]
    linear_combination basisVec i x * h2
  have hk : ∀ k, InTwistedB0 A K (basisVec k) := fun k => by
    have W := B0_walk (K := K) A (app (rev A (A.connected i)) (A.connected k))
    exact B0_congr A (InTwistedB0.add W (InTwistedB0.smul
      (signVal (walkHolonomy A.sign (app (rev A (A.connected i)) (A.connected k)))) hi))
      (fun x => by ring)
  exact B0_congr A (B0_sum A Finset.univ (fun k x => f k * basisVec k x)
    (fun k _ => InTwistedB0.smul (f k) (hk k))) (fun x => basis_sum f x)

lemma dr_trans (A : FlatAtlas n) {p q r : Fin n × Bool} (h1 : DoubleReach A p q)
    (h2 : DoubleReach A q r) : DoubleReach A p r := by
  induction h1 with
  | refl _ => exact h2
  | step h _ ih => exact DoubleReach.step h (ih h2)

lemma lift (A : FlatAtlas n) : ∀ {i k : Fin n} (w : Walk A.adj i k) (σ : Bool),
    DoubleReach A (i, σ) (k, signMul (walkHolonomy A.sign w) σ)
  | _, _, Walk.nil _, σ => by
    show DoubleReach A _ (_, signMul true σ)
    rw [b1]; exact DoubleReach.refl _
  | _, _, Walk.cons (i := i) (j := j) h w, σ => by
    refine DoubleReach.step (q := (j, signMul (A.sign i j) σ)) ⟨h, rfl⟩ ?_
    show DoubleReach A _ (_, signMul (signMul _ (walkHolonomy A.sign w)) σ)
    have := lift A w (signMul (A.sign i j) σ)
    rwa [b10] at this

lemma inv (A : FlatAtlas n) (s : Fin n → Bool)
    (hs : ∀ i j, A.adj i j = true → A.sign i j = signMul (s i) (s j))
    {p q : Fin n × Bool} (h : DoubleReach A p q) : signMul (s p.1) p.2 = signMul (s q.1) q.2 := by
  induction h with
  | refl _ => rfl
  | step hpq _ ih =>
    rw [← ih, hpq.2, hs _ _ hpq.1]; exact b6 _ _ _

end SB284259

open SB284259 in
theorem OMA.solution : type_of% @OMA.S_mo_284259.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n A K _ twoInv h2 h1
    refine ⟨⟨cob_loops A, loops_cob A⟩, ⟨fun ⟨s, hs⟩ => ?_, fun ⟨v, hv, i, hi⟩ => ?_⟩⟩
    · refine ⟨fun i => signVal (s i), fun i j h => ?_, A.base, ?_⟩
      · show signVal (s j) = signVal (A.sign i j) * signVal (s i)
        rw [hs i j h, sv_mul]
        linear_combination (-(signVal (s j) : K)) * sv_sq (K := K) (s i)
      · exact sv_ne h1 _
    · exact loops_cob A (sec_loops A twoInv h2 v hv i hi)
  · intro n A K _ twoInv h2
    refine ⟨fun ⟨s, hs⟩ => ⟨fun a => ?_, fun v₁ v₂ hv₁ hv₂ hb => ?_⟩, fun hn v hv i => ?_⟩
    · refine ⟨fun i => a * signVal (s A.base) * signVal (s i), fun i j h => ?_, ?_⟩
      · show _ = _ * (_ * _ * _)
        rw [hs i j h, sv_mul]
        linear_combination (-a * signVal (s A.base) * signVal (s j)) * sv_sq (K := K) (s i)
      · show a * _ * _ = a
        rw [mul_assoc, sv_sq, mul_one]
    · funext k
      rw [sec_walk A v₁ hv₁ (A.connected k), sec_walk A v₂ hv₂ (A.connected k), hb]
    · by_contra hi
      exact hn (loops_cob A (sec_loops A twoInv h2 v hv i hi))
  · intro n A K _ twoInv h2
    refine ⟨fun s hs => ⟨fun f => ⟨fun hf => ?_, fun hf => ?_⟩, fun c => ?_⟩, all_B0 A twoInv h2⟩
    · unfold twistedAug; rw [sf]
      induction hf with
      | zero => simp
      | edge i j h =>
        simp only [mul_sub, Finset.sum_sub_distrib, basisVec, mul_ite, mul_one, mul_zero,
          Finset.sum_ite_eq', Finset.mem_univ, if_true]
        rw [hs i j h, sv_mul]
        linear_combination (-signVal (s j)) * sv_sq (K := K) (s i)
      | add _ _ ih1 ih2 => simp only [mul_add, Finset.sum_add_distrib, ih1, ih2, add_zero]
      | smul c _ ih =>
        simp only [mul_left_comm _ c, ← Finset.mul_sum, ih, mul_zero]
    · unfold twistedAug at hf; rw [sf] at hf
      have hw : ∀ k, InTwistedB0 A K
          (fun x => basisVec k x - signVal (signMul (s A.base) (s k)) * basisVec A.base x) :=
        fun k => by
          have := B0_walk (K := K) A (A.connected k)
          rwa [hol_cob A s hs] at this
      refine B0_congr A (B0_sum A Finset.univ _ (fun k _ => InTwistedB0.smul (f k) (hw k)))
        (fun x => ?_)
      simp only [mul_sub, Finset.sum_sub_distrib, basis_sum, sv_mul]
      rw [show (∑ k, f k * (signVal (s A.base) * signVal (s k) * basisVec A.base x)) =
          signVal (s A.base) * basisVec A.base x * ∑ k, signVal (s k) * f k by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring, hf, mul_zero, sub_zero]
    · refine ⟨fun x => if x = A.base then c * signVal (s A.base) else 0, ?_⟩
      unfold twistedAug; rw [sf]
      simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      linear_combination c * sv_sq (K := K) (s A.base)
  · intro n A K _ twoInv h2
    refine ⟨⟨fun hn => ?_, fun ⟨s, hs⟩ hc => ?_⟩, fun F hF => ⟨fun i j h => ?_, fun i σ => ?_⟩,
      fun v hv => ⟨fun p q hpq => ?_, fun i σ => ?_⟩⟩
    · by_contra hcob
      apply hn
      have hl : ¬ AllLoopsTrivial A := fun h => hcob (loops_cob A h)
      simp only [AllLoopsTrivial, not_forall] at hl
      obtain ⟨i, w, hw⟩ := hl
      have hf : walkHolonomy A.sign w = false := by simpa using hw
      rintro ⟨a, σ⟩ ⟨b, τ⟩
      have r1 := lift A (app (rev A (A.connected a)) (A.connected i)) σ
      set ρ := signMul (walkHolonomy A.sign (app (rev A (A.connected a)) (A.connected i))) σ
      have r2 := lift A w ρ
      rw [hf] at r2
      have r3 := lift A (app (rev A (A.connected i)) (A.connected b))
        (signMul (walkHolonomy A.sign (app (rev A (A.connected i)) (A.connected b))) τ)
      rw [b9] at r3
      rcases b8 ρ (walkHolonomy A.sign (app (rev A (A.connected i)) (A.connected b))) τ with e | e
      · rw [e] at r3; exact dr_trans A r1 r3
      · rw [e] at r3; exact dr_trans A r1 (dr_trans A r2 r3)
    · have := inv A s hs (hc (A.base, true) (A.base, false))
      simp only at this
      cases hb : s A.base <;> rw [hb] at this <;> exact absurd this (by decide)
    · have e1 := hF.1 (i, true) (j, signMul (A.sign i j) true) ⟨h, rfl⟩
      have e2 := hF.2 j true
      cases hb : A.sign i j
      · rw [hb] at e1; simp only [signMul] at e1
        simp only [signVal]
        rw [show (!true) = false from rfl] at e2
        change F (j, false) = _ at e1
        rw [e1] at e2; linear_combination e2
      · rw [hb] at e1; simp only [signVal, one_mul]; exact e1
    · cases σ
      · simp only [signVal]; have := hF.2 i true; rw [show (!true) = false from rfl] at this
        rw [this]; ring
      · simp [signVal]
    · obtain ⟨⟨a, σ⟩, ⟨b, τ⟩⟩ := (p, q)
      rcases p with ⟨a, σ⟩; rcases q with ⟨b, τ⟩
      obtain ⟨h, ht⟩ := hpq
      simp only at ht h ⊢
      rw [ht, hv a b h, sv_mul]
      linear_combination (signVal σ * v a) * sv_sq (K := K) (A.sign a b)
    · cases σ <;> simp [signVal]
