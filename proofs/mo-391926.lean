import OMAStatements.S_mo_391926

namespace OMA.S_mo_391926

private def liftH (p : Hex) : Hex := (2*p.1-p.2, p.1+p.2)

private lemma lift_res (p : Hex) : res (liftH p) = 0 := by
  unfold res liftH
  dsimp
  omega

private def lowerH (p : Hex) : Hex :=
  ((p.1+p.2)/3, p.2-(p.1+p.2)/3)

private lemma lower_lift (p : Hex) : lowerH (liftH p) = p := by
  ext <;> dsimp [lowerH, liftH] <;> omega

private lemma lift_lower (p : Hex) (h : res p = 0) : liftH (lowerH p) = p := by
  unfold res at h
  ext <;> dsimp [lowerH, liftH] <;> omega

private def scaleH : Hex ≃ {p : Hex // res p = 0} where
  toFun p := ⟨liftH p, lift_res p⟩
  invFun p := lowerH p.val
  left_inv := lower_lift
  right_inv p := Subtype.ext (lift_lower p.val p.property)

private lemma lift_Q (p : Hex) : hexQ (liftH p) = 3 * hexQ p := by
  dsimp [hexQ, liftH]
  ring

private lemma lift_sign (p s : Hex) : dotH s (liftH p) = dotH (twist s) p := by
  dsimp [dotH, liftH, twist]
  ring

private def splitH : (Bool × ℤ × ℤ) ≃ Hex where
  toFun t := (2*t.2.1 + (if t.1 then 1 else 0), t.2.1 + t.2.2)
  invFun p := (decide (p.1 % 2 = 1), p.1 / 2, p.2 - p.1 / 2)
  left_inv := by
    rintro ⟨b,k,l⟩
    cases b <;> simp
    omega
  right_inv := by
    rintro ⟨x,y⟩
    simp
    split <;> omega

private lemma unary_proof : unaryBlocks := by
  intro A B C hA
  let f : ℤ → {m : ℤ // m ≡ B [ZMOD 2*A]} :=
    fun k => ⟨2*A*k + B, by
      rw [Int.modEq_iff_dvd]
      exact ⟨-k, by ring⟩⟩
  have bij : Function.Bijective f := by
    constructor
    · intro k l h
      have hh : 2*A*k + B = 2*A*l + B := congrArg Subtype.val h
      exact mul_left_cancel₀ (show 2*A ≠ 0 by positivity) (add_right_cancel hh)
    · rintro ⟨m,h⟩
      obtain ⟨k,hk⟩ := Int.modEq_iff_dvd.mp h
      refine ⟨-k, Subtype.ext ?_⟩
      change 2*A*(-k) + B = m
      linear_combination hk
  refine ⟨Equiv.ofBijective f bij, fun k => ?_⟩
  change _ = (2*A*k + B)^2 + 4*A*C - B^2
  ring

/- The common residue of the three output pairs is c modulo 3. -/
private def encodeE : Root → Triple
  | (c,x,y,u,v,z) => ((2*x-y-c,x+y-c), (2*u-v-c,u+v-c), (c-2*z,-z))

private def coherent (t : Triple) : Prop :=
  res t.2.1 = res t.1 ∧ res t.2.2 = res t.1

private def decodeE : Triple → Root
  | (p,q,r) =>
    let c := r.1 - 2*r.2
    let x := (p.1+p.2+2*c)/3
    let u := (q.1+q.2+2*c)/3
    (c,x,p.2+c-x,u,q.2+c-u,-r.2)

private lemma encoded (t : Root) : coherent (encodeE t) := by
  obtain ⟨c,x,y,u,v,z⟩ := t
  dsimp [coherent, encodeE, res]
  omega

private lemma decode_encode (t : Root) : decodeE (encodeE t) = t := by
  obtain ⟨c,x,y,u,v,z⟩ := t
  simp only [decodeE, encodeE, Prod.mk.injEq]
  omega

private lemma encode_decode (t : Triple) (h : coherent t) : encodeE (decodeE t) = t := by
  obtain ⟨⟨a,b⟩,⟨d,e⟩,f,g⟩ := t
  dsimp [coherent, res] at h
  simp only [decodeE, encodeE, Prod.mk.injEq]
  omega

private def sumQ (t : Triple) : ℤ := hexQ t.1 + hexQ t.2.1 + hexQ t.2.2

private def sumS (s t : Triple) : ℤ :=
  dotH s.1 t.1 + dotH s.2.1 t.2.1 + dotH s.2.2 t.2.2

private lemma encode_Q (t : Root) : sumQ (encodeE t) = 3 * rootQ t := by
  obtain ⟨c,x,y,u,v,z⟩ := t
  dsimp [sumQ, encodeE, rootQ, hexQ]
  ring

private lemma encode_sign (s t : Root) :
    sumS (factors s) (encodeE t) ≡ dotE s t [ZMOD 2] := by
  obtain ⟨a,b,d,e,f,g⟩ := s
  obtain ⟨c,x,y,u,v,z⟩ := t
  dsimp [sumS, encodeE, dotH, factors, dotE]
  rw [Int.modEq_iff_dvd]
  exact ⟨b*(c-x) + d*(y+z-x) + e*(c-u) + f*(v+z-u) + (a+g)*z, by ring⟩

/- Off zero, each pair can be negated to match the first residue in
exactly one way. The two independent choices account for the factor 4. -/
private def flipH (b : Bool) (p : Hex) : Hex :=
  if b then (-p.1,-p.2) else p

private def mismatch (p q : Hex) : Bool := decide (res p ≠ res q)

private lemma flip_twice (b : Bool) (p : Hex) : flipH b (flipH b p) = p := by
  cases b <;> simp [flipH]

private lemma flip_Q (b : Bool) (p : Hex) : hexQ (flipH b p) = hexQ p := by
  cases b <;> simp [flipH, hexQ]

private lemma flip_S (b : Bool) (s p : Hex) :
    dotH s (flipH b p) ≡ dotH s p [ZMOD 2] := by
  cases b
  · exact Int.ModEq.refl _
  · rw [Int.modEq_iff_dvd]
    refine ⟨dotH s p, ?_⟩
    simp [flipH, dotH]
    ring

private lemma flip_ne (b : Bool) (p : Hex) (h : res p ≠ 0) :
    res (flipH b p) ≠ 0 := by
  cases b <;> simp [flipH, res] at * <;> omega

private lemma match_res (p q : Off) :
    res (flipH (mismatch p.val q.val) q.val) = res p.val := by
  obtain ⟨p,hp⟩ := p
  obtain ⟨q,hq⟩ := q
  change res (flipH (mismatch p q) q) = res p
  by_cases h : res p = res q
  · simp [mismatch, flipH, h]
  · have hm : mismatch p q = true := decide_eq_true h
    rw [hm]
    change (-q.1 + -q.2) % 3 = res p
    unfold res at *
    omega

private lemma match_flip (b : Bool) (p q : Hex) (hp : res p ≠ 0)
    (hq : res q = res p) : mismatch p (flipH b q) = b := by
  cases b <;> simp [flipH, mismatch, res] at * <;> omega

private def distribute (b : Four) (t : Triple) (h : coherent t) : Products :=
  if hp : res t.1 = 0 then
    .inl (b, lowerH t.1, lowerH t.2.1, lowerH t.2.2)
  else
    .inr (⟨t.1,hp⟩, ⟨flipH b.1 t.2.1, flip_ne _ _ (h.1.trans_ne hp)⟩,
      ⟨flipH b.2 t.2.2, flip_ne _ _ (h.2.trans_ne hp)⟩)

private def gather : Products → Four × Triple
  | .inl (b,p,q,r) => (b, liftH p, liftH q, liftH r)
  | .inr (p,q,r) =>
    let i := mismatch p.val q.val
    let j := mismatch p.val r.val
    ((i,j), p.val, flipH i q.val, flipH j r.val)

private lemma gathered (w : Products) : coherent (gather w).2 := by
  rcases w with ⟨b,p,q,r⟩ | ⟨p,q,r⟩
  · simp [gather, coherent, lift_res]
  · exact ⟨match_res p q, match_res p r⟩

private lemma gather_distribute (b : Four) (t : Triple) (h : coherent t) :
    gather (distribute b t h) = (b,t) := by
  unfold distribute
  split
  next hp =>
    dsimp [gather]
    rw [lift_lower _ hp, lift_lower _ (h.1.trans hp), lift_lower _ (h.2.trans hp)]
  next hp =>
    dsimp [gather]
    rw [match_flip _ _ _ hp h.1, match_flip _ _ _ hp h.2, flip_twice, flip_twice]

private lemma distribute_gather (w : Products) :
    distribute (gather w).1 (gather w).2 (gathered w) = w := by
  rcases w with ⟨b,p,q,r⟩ | ⟨p,q,r⟩
  · simp [distribute, gather, lift_res, lower_lift]
  · simp [distribute, gather, p.property, flip_twice]

private def dissection : Four × Root ≃ Products where
  toFun a := distribute a.1 (encodeE a.2) (encoded a.2)
  invFun w := ((gather w).1, decodeE (gather w).2)
  left_inv a := by
    simp only [gather_distribute, decode_encode]
  right_inv w := by
    simp only [encode_decode _ (gathered w)]
    exact distribute_gather w

private lemma gather_Q (w : Products) : exponent w = sumQ (gather w).2 := by
  rcases w with ⟨b,p,q,r⟩ | ⟨p,q,r⟩
  · simp only [exponent, gather, sumQ, lift_Q, mul_add]
  · simp only [exponent, gather, sumQ, flip_Q]

private lemma gather_S (s : Triple) (w : Products) :
    character s w ≡ sumS s (gather w).2 [ZMOD 2] := by
  rcases w with ⟨b,p,q,r⟩ | ⟨p,q,r⟩
  · simp only [character, gather, sumS, lift_sign, Int.ModEq.refl]
  · exact ((Int.ModEq.refl _).add (flip_S (mismatch p.val q.val) s.2.1 q.val).symm).add
      (flip_S (mismatch p.val r.val) s.2.2 r.val).symm

private lemma signed_proof : signedFormula := by
  refine ⟨⟨dissection, ?_⟩, ⟨scaleH, fun p => ⟨lift_Q p, lift_sign p⟩⟩, ⟨splitH, ?_⟩⟩
  · intro b t
    have key : gather (dissection (b,t)) = (b, encodeE t) :=
      gather_distribute _ _ (encoded t)
    constructor
    · rw [gather_Q, key]
      exact encode_Q t
    · intro s
      apply (gather_S _ _).trans
      rw [key]
      exact encode_sign s t
  · intro b k l
    dsimp [splitH, hexQ, dotH]
    constructor
    · ring
    · intro s
      ring

private lemma finite_shell (n : ℤ) : {t : Root | 3 * rootQ t = n}.Finite := by
  let I := Set.Icc (- (2*n+1)) (2*n+1)
  have hI : I.Finite := Set.finite_Icc _ _
  have hbox := hI.prod hI
  have hQ (p : Hex) : p.1^2 + p.2^2 ≤ 2 * hexQ p := by
    unfold hexQ
    nlinarith [sq_nonneg (p.1 - p.2)]
  have hpos (p : Hex) : 0 ≤ hexQ p := by nlinarith [hQ p]
  have bound (p : Hex) (h : hexQ p ≤ n) : p ∈ I ×ˢ I := by
    have hp := hQ p
    have single (x : ℤ) (hx : x^2 ≤ 2*n) : x ∈ I := by
      constructor <;> nlinarith [sq_nonneg (x-1), sq_nonneg (x+1)]
    exact ⟨single p.1 (by nlinarith), single p.2 (by nlinarith)⟩
  apply (hbox.prod (hbox.prod hbox)).of_injOn (f := encodeE) _
    (Function.LeftInverse.injective decode_encode).injOn
  intro t ht
  have h : sumQ (encodeE t) = n := (encode_Q t).trans ht
  unfold sumQ at h
  have hp := hpos (encodeE t).1
  have hq := hpos (encodeE t).2.1
  have hr := hpos (encodeE t).2.2
  exact ⟨bound _ (by omega), bound _ (by omega), bound _ (by omega)⟩

private lemma coeff_proof : coefficients := by
  intro n
  refine ⟨finite_shell n, fun s => ?_⟩
  obtain ⟨⟨h,hh⟩, _⟩ := signed_proof
  let f : Four × Root → ℤ := fun t => term n (3 * rootQ t.2) (dotE s t.2)
  have hf : Summable f := by
    apply summable_of_hasFiniteSupport
    apply ((Set.finite_univ (α := Four)).prod (finite_shell n)).subset
    intro t ht
    refine ⟨Set.mem_univ _, ?_⟩
    change 3 * rootQ t.2 = n
    by_contra he
    exact ht (if_neg he)
  rw [← h.tsum_eq (fun w => term n (exponent w) (character (factors s) w))]
  have eq : (fun t : Four × Root => term n (exponent (h t))
      (character (factors s) (h t))) = f := by
    funext ⟨b,t⟩
    dsimp only [f, term]
    rw [(hh b t).1, ((hh b t).2 s).eq]
  rw [eq, hf.tsum_prod, tsum_fintype (β := Four)]
  simp [f, Four]

private abbrev ResidueBox (D : ℤ) (n : ℕ) := Fin n → ↥(Finset.Ico (0 : ℤ) D)

private def liftCoordinates {n : ℕ} {I : Type} (D : ℤ) (hD : 0 < D)
    (f : (Fin n → ℤ) → ℤ) (e : (I × (Fin n → ℤ)) ≃ (Fin n → ℤ)) :
    ((ResidueBox D n × I) × (Fin (n + 1) → ℤ)) ≃ (Fin (n + 1) → ℤ) where
  toFun p :=
    let y := e (p.1.2, Fin.tail p.2)
    Fin.cons (α := fun _ => ℤ) (p.2 0 - f y) (fun j => (p.1.1 j).val + D * y j)
  invFun z :=
    let y := fun j : Fin n => z j.succ / D
    let w := e.symm y
    let r : ResidueBox D n := fun j => ⟨z j.succ % D,
      Finset.mem_Ico.mpr ⟨Int.emod_nonneg _ hD.ne', Int.emod_lt_of_pos _ hD⟩⟩
    ((r, w.1), Fin.cons (α := fun _ => ℤ) (z 0 + f y) w.2)
  left_inv := by
    rintro ⟨⟨r, i⟩, z⟩
    have hr (j : Fin n) := Finset.mem_Ico.mp (r j).property
    have hd (j : Fin n) (x : ℤ) : ((r j).val + D * x) / D = x := by
      rw [Int.add_mul_ediv_left _ _ hD.ne', Int.ediv_eq_zero_of_lt (hr j).1 (hr j).2, zero_add]
    have hm (j : Fin n) (x : ℤ) : ((r j).val + D * x) % D = (r j).val := by
      rw [Int.add_mul_emod_self_left, Int.emod_eq_of_lt (hr j).1 (hr j).2]
    simp only [Fin.cons_succ, Fin.cons_zero, hd, e.symm_apply_apply, sub_add_cancel,
      Fin.cons_self_tail]
    congr 2
    funext j
    exact Subtype.ext (hm j _)
  right_inv := by
    intro z
    simp only [Fin.tail_cons, Fin.cons_zero, Prod.mk.eta, e.apply_symm_apply,
      add_sub_cancel_right, Int.emod_add_mul_ediv]
    exact Fin.cons_self_tail z

private def liftLinear {n : ℕ} (D : ℤ) (f : (Fin n → ℤ) →ₗ[ℤ] ℤ)
    (H : (Fin n → ℤ) →ₗ[ℤ] (Fin n → ℤ)) :
    (Fin (n + 1) → ℤ) →ₗ[ℤ] (Fin (n + 1) → ℤ) where
  toFun z := Fin.cons (α := fun _ => ℤ) (z 0 - f (H (Fin.tail z))) (D • H (Fin.tail z))
  map_add' := by
    intro x y
    have ht : Fin.tail (x + y) = Fin.tail x + Fin.tail y := rfl
    funext j
    cases j using Fin.cases <;> simp [ht]
    ring
  map_smul' := by
    intro a x
    have ht : Fin.tail (a • x) = a • Fin.tail x := rfl
    funext j
    simp only [ht, map_smul]
    cases j using Fin.cases <;> simp <;> ring

private def tailInclusion (n : ℕ) : (Fin n → ℤ) →ₗ[ℤ] (Fin (n + 1) → ℤ) where
  toFun y := Fin.cons (α := fun _ => ℤ) 0 y
  map_add' := by
    intro x y
    funext j
    cases j using Fin.cases <;> simp
  map_smul' := by
    intro c y
    funext j
    cases j using Fin.cases <;> simp

private lemma head_decomp {n : ℕ} (x : ℤ) (y : Fin n → ℤ) :
    Fin.cons (α := fun _ => ℤ) x y =
      x • (Fin.cons (α := fun _ : Fin (n + 1) => ℤ) 1 0) + tailInclusion n y := by
  funext j
  cases j using Fin.cases <;> simp [tailInclusion]

private lemma head_expand {M : Type*} [AddCommGroup M] (Q : QuadraticMap ℤ M ℤ)
    (v s t : M) (x : ℤ) (h : Q.polarBilin v t = 0) :
    Q (x • v + (s + t)) = Q (s + t) + Q v * x ^ 2 + Q.polarBilin v s * x := by
  rw [QuadraticMap.map_add Q (x • v) (s + t), Q.map_smul, ← QuadraticMap.polarBilin_apply_apply,
    map_smul, LinearMap.smul_apply, map_add (Q.polarBilin v), h]
  simp only [smul_eq_mul]
  ring

/-- One common linear change of variables, finitely many translates, and positive
one-dimensional quadratic blocks. The indexing works for every affine offset. -/
theorem integral_lattice_blocks {M : Type*} [AddCommGroup M] (Q : QuadraticMap ℤ M ℤ)
    (hQ : Q.PosDef) (n : ℕ) (L : (Fin n → ℤ) →ₗ[ℤ] M) (hL : Function.Injective L) :
    ∃ I : Type, Finite I ∧
      ∃ (e : (I × (Fin n → ℤ)) ≃ (Fin n → ℤ)) (H : (Fin n → ℤ) →ₗ[ℤ] (Fin n → ℤ))
        (a : Fin n → ℤ)
        (b : M → I → Fin n → ℤ) (c : M → I → ℤ),
        (∀ i z, e (i, z) = e (i, 0) + H z) ∧ (∀ j, 0 < a j) ∧ ∀ (w : M) (i : I) (z : Fin n → ℤ),
          Q (w + L (e (i, z))) = c w i + ∑ j, (a j * (z j) ^ 2 + b w i j * z j) := by
  induction n with
  | zero =>
    refine ⟨Unit, inferInstance, Equiv.punitProd _, 0, 0, 0, fun w _ => Q w, ?_, ?_, ?_⟩
    · exact fun _ _ => Subsingleton.elim _ _
    · exact fun j => Fin.elim0 j
    · intro w i z
      have hz : z = 0 := Subsingleton.elim _ _
      change Q (w + L z) = _
      rw [hz, map_zero, add_zero]
      simp
  | succ n ih =>
    let v := L (Fin.cons (α := fun _ : Fin (n + 1) => ℤ) 1 0)
    let T := L.comp (tailInclusion n)
    have hcoord (x : ℤ) (y : Fin n → ℤ) :
        L (Fin.cons (α := fun _ => ℤ) x y) = x • v + T y := by
      rw [head_decomp, map_add, map_smul]
      rfl
    have hv : v ≠ 0 := by
      intro h
      have hv0 : Fin.cons (α := fun _ : Fin (n + 1) => ℤ) 1 0 = 0 :=
        hL (h.trans (map_zero L).symm)
      simpa using congrFun hv0 0
    -- This dilation clears the denominator of the projection onto the head.
    let D := 2 * Q v
    have hD : 0 < D := mul_pos (by decide) (hQ v hv)
    let f := (Q.polarBilin v).comp T
    let J : (Fin n → ℤ) →ₗ[ℤ] M := D • T - f.smulRight v
    have hJ (y : Fin n → ℤ) :
        J y = L (Fin.cons (α := fun _ => ℤ) (-f y) (D • y)) := by
      change D • T y - f y • v = _
      rw [hcoord, map_smul, neg_smul]
      abel
    have hJi : Function.Injective J := by
      intro x y hxy
      rw [hJ, hJ] at hxy
      funext j
      apply mul_left_cancel₀ hD.ne'
      simpa only [Fin.cons_succ, Pi.smul_apply, smul_eq_mul] using
        congrFun (hL hxy) j.succ
    have horth (y : Fin n → ℤ) : Q.polarBilin v (J y) = 0 := by
      have hvv : Q.polarBilin v v = D := by
        rw [QuadraticMap.polarBilin_apply_apply, Q.polar_self, two_smul]
        exact (two_mul _).symm
      change Q.polarBilin v (D • T y - f y • v) = 0
      rw [map_sub, map_smul, map_smul, hvv, smul_eq_mul, smul_eq_mul]
      change D * f y - f y * D = 0
      ring
    obtain ⟨I, hI, e, H, a, b, c, hlin, ha, he⟩ := ih J hJi
    let S (w : M) (r : ResidueBox D n) := w + T (fun j => (r j).val)
    refine ⟨ResidueBox D n × I, inferInstance, liftCoordinates D hD f e, liftLinear D f H,
      Fin.cons (α := fun _ => ℤ) (Q v) a,
      fun w i => Fin.cons (α := fun _ => ℤ) (Q.polarBilin v (S w i.1)) (b (S w i.1) i.2),
      fun w i => c (S w i.1) i.2, ?_, ?_, ?_⟩
    · rintro ⟨r, i⟩ z
      have ht : Fin.tail (0 : Fin (n + 1) → ℤ) = 0 := rfl
      funext j
      cases j using Fin.cases <;>
        simp [liftCoordinates, liftLinear, ht, hlin i (Fin.tail z)] <;> ring
    · intro j
      cases j using Fin.cases with
      | zero => simpa using hQ v hv
      | succ k => simpa using ha k
    · rintro w ⟨r, i⟩ z
      let y := e (i, Fin.tail z)
      have split :
          w + L (liftCoordinates D hD f e ((r, i), z)) = z 0 • v + (S w r + J y) := by
        change w + L (Fin.cons (α := fun _ => ℤ) (z 0 - f y)
          ((fun j => (r j).val) + D • y)) = _
        rw [hcoord, map_add, sub_smul]
        change _ = z 0 • v + ((w + T (fun j => (r j).val)) + (D • T y - f y • v))
        rw [map_smul]
        abel
      rw [split, head_expand Q v _ _ _ (horth y), Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      have tail := he (S w r) i (Fin.tail z)
      rw [show Q (S w r + J y) = _ from tail]
      simp only [Fin.tail]
      ring

/-- A further finite residue split makes any periodic weight constant on each block. -/
theorem periodic_lattice_blocks {M R : Type*} [AddCommGroup M] (Q : QuadraticMap ℤ M ℤ)
    (hQ : Q.PosDef) (n : ℕ) (L : (Fin n → ℤ) →ₗ[ℤ] M) (hL : Function.Injective L)
    (p : ℕ) [NeZero p] (u : (Fin n → ℤ) → R) (hu : ∀ x y, u (x + (p : ℤ) • y) = u x) :
    ∃ I : Type, Finite I ∧
      ∃ (e : (I × (Fin n → ℤ)) ≃ (Fin n → ℤ)) (H : (Fin n → ℤ) →ₗ[ℤ] (Fin n → ℤ))
        (a : Fin n → ℤ) (b : M → I → Fin n → ℤ) (c : M → I → ℤ) (s : I → R),
        (∀ i z, e (i, z) = e (i, 0) + (p : ℤ) • H z) ∧ (∀ j, 0 < a j) ∧
        (∀ i z, u (e (i, z)) = s i) ∧ ∀ (w : M) (i : I) (z : Fin n → ℤ),
          Q (w + L (e (i, z))) = c w i + ∑ j, (a j * (z j) ^ 2 + b w i j * z j) := by
  let J := (p : ℤ) • L
  have hJ : Function.Injective J := by
    intro x y h
    have hxy : (p : ℤ) • x = (p : ℤ) • y := hL (by rw [map_smul, map_smul]; exact h)
    funext j
    exact mul_left_cancel₀ (Int.natCast_ne_zero.mpr (NeZero.ne p)) (congrFun hxy j)
  obtain ⟨I, hI, e, H, a, b, c, hlin, ha, he⟩ := integral_lattice_blocks Q hQ n J hJ
  let E : (((Fin n → Fin p) × I) × (Fin n → ℤ)) ≃ (Fin n → ℤ) :=
    (Equiv.prodAssoc _ _ _).trans <|
    ((Equiv.refl _).prodCongr e).trans <|
    (Equiv.prodComm _ _).trans <|
    (Equiv.arrowProdEquivProdArrow (Fin n) (fun _ => ℤ) (fun _ => Fin p)).symm.trans <|
    (Equiv.refl (Fin n)).arrowCongr (Int.divModEquiv p).symm
  let r (t : Fin n → Fin p) : Fin n → ℤ := fun j => (t j).val
  have hE (t : Fin n → Fin p) (i : I) (z : Fin n → ℤ) :
      E ((t, i), z) = r t + (p : ℤ) • e (i, z) := by
    funext j
    change e (i, z) j * p + r t j = r t j + (p : ℤ) * e (i, z) j
    ring
  refine ⟨(Fin n → Fin p) × I, inferInstance, E, H, a,
    fun w i => b (w + L (r i.1)) i.2, fun w i => c (w + L (r i.1)) i.2,
    fun i => u (r i.1), ?_, ha, ?_, ?_⟩
  · rintro ⟨t, i⟩ z
    rw [hE, hE, hlin i z, smul_add, add_assoc]
  · rintro ⟨t, i⟩ z
    rw [hE, hu]
  · rintro w ⟨t, i⟩ z
    rw [hE, map_add L, map_smul L, ← add_assoc]
    exact he (w + L (r t)) i z

end OMA.S_mo_391926

open OMA.S_mo_391926

theorem OMA.solution : type_of% @OMA.S_mo_391926.main := by
  exact ⟨signed_proof, coeff_proof, @integral_lattice_blocks, @periodic_lattice_blocks, unary_proof⟩
