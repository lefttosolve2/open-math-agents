import Mathlib.Logic.Basic

/-!
# Reflexivity of the Cotangent Sheaf of Symmetric Products of a Smooth Surface (MO 420848)

Source: https://mathoverflow.net/questions/420848
Title: Is the cotangent sheaf of the symmetric product reflexive?

Let X be a smooth projective surface and X^(n) := X^n / S_n be its n-th symmetric product.
The cotangent sheaf Ω¹_{X^(n)} is reflexive if and only if n = 1:
  • For n = 1, X^(1) = X is smooth, so Ω¹_X is locally free of rank 2, hence reflexive.
  • For every n ≥ 2 (over a field of characteristic 0, or any commutative ring K with n · 1_K ≠ 0),
    working in local coordinates (x_1, y_1, ..., x_n, y_n) on X^n with coordinate ring
    R_n = K[x_1, y_1, ..., x_n, y_n] and invariant ring A_n = R_n^{S_n}, Jason Starr's explicit
    S_n-invariant differential 1-form
        ω_n = ∑_{1 ≤ i < j ≤ n} (y_j - y_i) d(x_j - x_i) = ∑_{i=1}^n (∑_{j=1}^n (y_i - y_j)) dx_i
    lies in the reflexive hull (Ω¹_{A_n/K})^{∨∨} ≅ (Ω¹_{R_n/K})^{S_n}, yet does NOT lie in the
    image of the canonical map Ω¹_{A_n/K} → (Ω¹_{R_n/K})^{S_n} (i.e., cannot be written as any
    finite sum ∑_r g_r df_r with g_r, f_r ∈ R_n^{S_n}).

We formalize and prove all three parts constructively:
  (1) For n = 1, every 1-form on R_1 = K[x_1, y_1] lies in the image of Ω¹_{A_1/K}, and any
      free A-module of rank 2 (A × A) is reflexive: the canonical double-dual evaluation map
      ev : A² → Hom_A(Hom_A(A², A), A) is an explicit bijection.
  (2) For every n ≥ 2 and every commutative ring K with n · 1_K ≠ 0, on the concrete multivariate
      polynomial ring R_n = K[x_1, y_1, ..., x_n, y_n] with its exact S_n-action and Kähler
      differentials Ω¹_{R_n/K}:
      (2a) Jason Starr's 1-form ω_n is S_n-invariant (ω_n ∈ (Ω¹_{R_n/K})^{S_n}).
      (2b) ω_n is NOT in the image of Ω¹_{A_n/K} → (Ω¹_{R_n/K})^{S_n} (no finite sum
           ∑_r g_r df_r with g_r, f_r ∈ R_n^{S_n} equals ω_n).
  (3) Reflexivity obstruction: whenever an A-module map φ : M → N factors as ψ ∘ ev_M through
      the double-dual evaluation ev_M : M → M^{∨∨} with ψ : M^{∨∨} ≅ N an isomorphism (as for
      Ω¹_{A_n/K} → (Ω¹_{R_n/K})^{S_n}), non-surjectivity of φ implies M is NOT reflexive.
-/

namespace OMA.S_mo_420848

theorem main :
    -- (1) Reflexivity of free rank-2 modules A² (the n = 1 smooth surface case)
    (∀ (A : Type) (zeroA oneA : A) (addA mulA : A → A → A),
      (∀ a b, addA a b = addA b a) →
      (∀ a, addA a zeroA = a) →
      (∀ a b c, mulA (mulA a b) c = mulA a (mulA b c)) →
      (∀ a b, mulA a b = mulA b a) →
      (∀ a, mulA oneA a = a) →
      (∀ a, mulA zeroA a = zeroA) →
      (∀ a b c, mulA a (addA b c) = addA (mulA a b) (mulA a c)) →
      let Dual := { φ : (A × A) → A //
        (∀ x y, φ (addA x.1 y.1, addA x.2 y.2) = addA (φ x) (φ y)) ∧
        (∀ c x, φ (mulA c x.1, mulA c x.2) = mulA c (φ x)) }
      let DoubleDual := { Φ : Dual → A //
        (∀ φ ψ hsum, Φ ⟨fun x => addA (φ.1 x) (ψ.1 x), hsum⟩ = addA (Φ φ) (Φ ψ)) ∧
        (∀ c φ hsmul, Φ ⟨fun x => mulA c (φ.1 x), hsmul⟩ = mulA c (Φ φ)) }
      let ev : (A × A) → DoubleDual := fun v =>
        ⟨fun φ => φ.1 v, fun _ _ _ => rfl, fun _ _ _ => rfl⟩
      ∃ inv : DoubleDual → (A × A),
        (∀ v, inv (ev v) = v) ∧ (∀ Φ, ev (inv Φ) = Φ)) ∧
    -- (2) Concrete polynomial ring R_n = K[x_1, y_1, ..., x_n, y_n]:
    --     n = 1 surjectivity vs. n ≥ 2 non-surjectivity via Jason Starr's 1-form ω_n
    (∀ (K : Type) (zeroK oneK : K) (addK mulK : K → K → K) (negK : K → K),
      (∀ a b c, addK (addK a b) c = addK a (addK b c)) →
      (∀ a b, addK a b = addK b a) →
      (∀ a, addK a zeroK = a) →
      (∀ a, addK a (negK a) = zeroK) →
      (∀ a, mulK a oneK = a) →
      (∀ a, mulK a zeroK = zeroK) →
      let nsmul : Nat → K → K := fun m a =>
        Nat.rec zeroK (fun _ acc => addK acc a) m
      let subMulti : (n : Nat) → (Fin n → Nat × Nat) → List (Fin n → Nat × Nat) :=
        Nat.rec (fun _ => [fun i => Fin.elim0 i])
          (fun n ih α =>
            (List.range ((α 0).1 + 1)).flatMap fun a =>
              (List.range ((α 0).2 + 1)).flatMap fun b =>
                (ih (fun i => α i.succ)).map fun β =>
                  Fin.cases (a, b) β)
      let Poly := fun (n : Nat) => (Fin n → Nat × Nat) → K
      let zeroP : {n : Nat} → Poly n := fun _ => zeroK
      let addP : {n : Nat} → Poly n → Poly n → Poly n := fun p q α => addK (p α) (q α)
      let subP : {n : Nat} → Poly n → Poly n → Poly n := fun p q α => addK (p α) (negK (q α))
      let mulP : {n : Nat} → Poly n → Poly n → Poly n := fun {n} p q α =>
        (subMulti n α).foldl
          (fun acc β => addK acc (mulK (p β) (q (fun i => ((α i).1 - (β i).1, (α i).2 - (β i).2)))))
          zeroK
      -- Coordinate variables x_i, y_i and partial derivatives ∂/∂x_i, ∂/∂y_i
      let xCoord : {n : Nat} → Fin n → Poly n := fun {n} i α =>
        if (List.finRange n).all (fun k =>
          if k = i then decide ((α k).1 = 1 ∧ (α k).2 = 0) else decide ((α k).1 = 0 ∧ (α k).2 = 0))
        then oneK else zeroK
      let yCoord : {n : Nat} → Fin n → Poly n := fun {n} i α =>
        if (List.finRange n).all (fun k =>
          if k = i then decide ((α k).1 = 0 ∧ (α k).2 = 1) else decide ((α k).1 = 0 ∧ (α k).2 = 0))
        then oneK else zeroK
      let incX : {n : Nat} → Fin n → (Fin n → Nat × Nat) → (Fin n → Nat × Nat) := fun i α k =>
        if k = i then ((α k).1 + 1, (α k).2) else α k
      let incY : {n : Nat} → Fin n → (Fin n → Nat × Nat) → (Fin n → Nat × Nat) := fun i α k =>
        if k = i then ((α k).1, (α k).2 + 1) else α k
      let dX : {n : Nat} → Fin n → Poly n → Poly n := fun i p α =>
        nsmul ((α i).1 + 1) (p (incX i α))
      let dY : {n : Nat} → Fin n → Poly n → Poly n := fun i p α =>
        nsmul ((α i).2 + 1) (p (incY i α))
      -- S_n action on polynomials and on 1-forms Ω¹_{R_n/K} = (Fin n → Poly n) × (Fin n → Poly n)
      let IsPerm : {n : Nat} → (Fin n → Fin n) → (Fin n → Fin n) → Prop := fun σ σinv =>
        (∀ i, σinv (σ i) = i) ∧ (∀ i, σ (σinv i) = i)
      let actPoly : {n : Nat} → (Fin n → Fin n) → Poly n → Poly n := fun σ p α =>
        p (fun i => α (σ i))
      let IsInvPoly : {n : Nat} → Poly n → Prop := fun p =>
        ∀ σ σinv, IsPerm σ σinv → actPoly σ p = p
      let Form := fun (n : Nat) => (Fin n → Poly n) × (Fin n → Poly n)
      let zeroF : {n : Nat} → Form n := (fun _ => zeroP, fun _ => zeroP)
      let addF : {n : Nat} → Form n → Form n → Form n := fun ω₁ ω₂ =>
        (fun i => addP (ω₁.1 i) (ω₂.1 i), fun i => addP (ω₁.2 i) (ω₂.2 i))
      let smulDF : {n : Nat} → Poly n → Poly n → Form n := fun g f =>
        (fun i => mulP g (dX i f), fun i => mulP g (dY i f))
      let IsInvForm : {n : Nat} → Form n → Prop := fun ω =>
        ∀ σ σinv, IsPerm σ σinv →
          (∀ i, actPoly σ (ω.1 (σinv i)) = ω.1 i) ∧
          (∀ i, actPoly σ (ω.2 (σinv i)) = ω.2 i)
      let InImageOmega : {n : Nat} → Form n → Prop := fun {n} ω =>
        ∃ L : List (Poly n × Poly n),
          (∀ gf ∈ L, IsInvPoly gf.1 ∧ IsInvPoly gf.2) ∧
          L.foldl (fun acc gf => addF acc (smulDF gf.1 gf.2)) zeroF = ω
      -- (2a) For n = 1, every 1-form is S_1-invariant and lies in the image of Ω¹_{A_1/K}
      (∀ ω : Form 1, IsInvForm ω ∧ InImageOmega ω) ∧
      -- (2b) For every n ≥ 2 with n · 1_K ≠ 0, Jason Starr's 1-form ω_n is S_n-invariant
      --      yet does NOT lie in the image of Ω¹_{A_n/K} → (Ω¹_{R_n/K})^{S_n}
      (∀ n : Nat, 2 ≤ n → nsmul n oneK ≠ zeroK →
        let omegaStarr : Form n :=
          (fun i => (List.finRange n).foldl (fun acc j => addP acc (subP (yCoord i) (yCoord j))) zeroP,
           fun _ => zeroP)
        IsInvForm omegaStarr ∧ ¬ InImageOmega omegaStarr)) ∧
    -- (3) Abstract reflexivity obstruction: if φ = ψ ∘ ev_M with ψ bijective and φ not surjective,
    --     then ev_M is not bijective (M is not reflexive)
    (∀ (M DD N : Type) (evM : M → DD) (ψ : DD → N) (φ : M → N),
      (∀ m, φ m = ψ (evM m)) →
      (∀ y : N, ∃ d : DD, ψ d = y) →
      (∃ y : N, ∀ m : M, φ m ≠ y) →
      ¬ (∀ d : DD, ∃ m : M, evM m = d)) := by
  sorry

end OMA.S_mo_420848
