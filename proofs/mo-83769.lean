import OMAStatements.S_mo_83769

namespace OMA.S_mo_83769
open MvPolynomial
variable {k : Type*} [Field k]
abbrev MI (k : Type*) [Field k] := Σ a : MatrixIndex k, Fin a.1 × Fin a.1
abbrev GI (k : Type*) [Field k] := Σ a : GLIndex k, Bool × Fin a.1 × Fin a.1
abbrev mc (x : MatrixProduct k) (i : MI k) : k := x i.1 i.2.1 i.2.2
abbrev gc (x : GLProduct k) (i : GI k) : k :=
  (Units.val (if i.2.1 then (x i.1)⁻¹ else x i.1)) i.2.2.1 i.2.2.2

abbrev PolyFun {X I : Type*} (c : X → I → k) (f : X → k) : Prop :=
  ∃ p : MvPolynomial I k, ∀ x, eval (c x) p = f x

lemma pl_var {X I : Type*} (c : X → I → k) (i : I) : PolyFun c (fun x => c x i) :=
  ⟨MvPolynomial.X i, by simp⟩
lemma pl_const {X I : Type*} (c : X → I → k) (a : k) : PolyFun c (fun _ => a) :=
  ⟨C a, by simp⟩
lemma pl_mul {X I : Type*} {c : X → I → k} {f g : X → k}
    (hf : PolyFun c f) (hg : PolyFun c g) : PolyFun c (fun x => f x * g x) := by
  obtain ⟨p,hp⟩ := hf
  obtain ⟨q,hq⟩ := hg
  exact ⟨p*q, by simp [hp,hq]⟩
lemma pl_sub {X I : Type*} {c : X → I → k} {f g : X → k}
    (hf : PolyFun c f) (hg : PolyFun c g) : PolyFun c (fun x => f x - g x) := by
  obtain ⟨p,hp⟩ := hf
  obtain ⟨q,hq⟩ := hg
  exact ⟨p-q, by simp [hp,hq]⟩
lemma pl_mat {X I D : Type*} [Fintype D] {c : X → I → k}
    {f g : X → Matrix D D k} (hf : ∀ i j, PolyFun c (fun x => f x i j))
    (hg : ∀ i j, PolyFun c (fun x => g x i j)) (i j : D) :
    PolyFun c (fun x => (f x * g x) i j) := by
  classical
  have h (l : D) := pl_mul (hf i l) (hg l j)
  choose p hp using h
  exact ⟨∑ l, p l, by simp [Matrix.mul_apply, hp]⟩

lemma pl_comp {X Y I J : Type*} (c : X → I → k) (d : Y → J → k) (f : X → Y)
    (hf : ∀ j, PolyFun c (fun x => d (f x) j)) (p : MvPolynomial J k) :
    PolyFun c (fun x => eval (d (f x)) p) := by
  classical
  choose q hq using hf
  refine ⟨aeval q p, fun x => ?_⟩
  change ((aeval (c x)) (aeval q p)) = (aeval (d (f x))) p
  have hh : (aeval (c x)).comp (aeval q) = aeval (d (f x)) := by
    ext j
    simp [hq]
  exact DFunLike.congr_fun hh p

abbrev vanish {X I : Type*} (c : X → I → k) (s : Set X) (x : X) : Prop :=
  ∀ p : MvPolynomial I k, (∀ y ∈ s, eval (c y) p = 0) → eval (c x) p = 0

lemma van_closed {X I : Type*} (c : X → I → k) (s : Set X) :
    polynomiallyClosed k c {x | vanish c s x} := by
  refine ⟨⨅ y : s, RingHom.ker (eval (c y)), ?_⟩
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_preimage, mem_zeroLocus_iff, Ideal.mem_iInf,
    RingHom.mem_ker, aeval_eq_eval]
  exact forall_congr' (fun p => by simp only [Subtype.forall])

lemma van_min {X I : Type*} {c : X → I → k} {s t : Set X} {x : X}
    (hx : vanish c s x) (hst : s ⊆ t) (ht : polynomiallyClosed k c t) : x ∈ t := by
  obtain ⟨J,rfl⟩ := ht
  change c x ∈ zeroLocus k J
  rw [mem_zeroLocus_iff]
  intro p hp
  rw [aeval_eq_eval]
  apply hx p
  intro y hy
  simpa only [aeval_eq_eval] using (mem_zeroLocus_iff.mp (hst hy)) p hp

lemma van_transfer {X I : Type*} {c : X → I → k} {s : Set X} {x : X}
    (hx : vanish c s x) {f g : X → k} (hf : PolyFun c f) (hg : PolyFun c g)
    (h : ∀ y ∈ s, f y = g y) : f x = g x := by
  obtain ⟨p,hp⟩ := pl_sub hf hg
  exact sub_eq_zero.mp ((hp x).symm.trans (hx p fun y hy => (hp y).trans (sub_eq_zero.mpr (h y hy))))

lemma van_map {X Y I J : Type*} {c : X → I → k} {d : Y → J → k} {s : Set X} {t : Set Y}
    {x : X} (hx : vanish c s x) {f : X → Y} (hf : ∀ j, PolyFun c (fun w => d (f w) j))
    (h : Set.MapsTo f s t) : vanish d t (f x) := by
  intro p hp
  obtain ⟨q,hq⟩ := pl_comp c d f hf p
  exact (hq x).symm.trans (hx q fun y hy => (hq y).trans (hp _ (h hy)))

lemma van_mul {X I : Type*} [Mul X] {c : X → I → k} {s : Set X} {x y : X}
    (hx : vanish c s x) (hy : vanish c s y)
    (hs : ∀ a ∈ s, ∀ b ∈ s, a*b ∈ s)
    (hl : ∀ a i, PolyFun c (fun b => c (a*b) i))
    (hr : ∀ b i, PolyFun c (fun a => c (a*b) i)) : vanish c s (x*y) := by
  intro p hp
  obtain ⟨q,hq⟩ := pl_comp c c (fun a => a*y) (hr y) p
  exact (hq x).symm.trans (hx q fun a ha => (hq a).trans
    (van_map hy (hl a) (fun _ hb => hs a ha _ hb) p hp))

lemma mvar (a : MatrixIndex k) (i j : Fin a.1) : PolyFun mc (fun x => x a i j) :=
  pl_var mc ⟨a,i,j⟩
lemma gvar (a : GLIndex k) (b : Bool) (i j : Fin a.1) :
    PolyFun gc (fun x => (Units.val (if b then (x a)⁻¹ else x a)) i j) :=
  pl_var gc ⟨a,b,i,j⟩

lemma pos_mul (n m : ℕ+) : positivePowers k (n+m) = positivePowers k n * positivePowers k m := by
  funext a
  exact pow_add a.2 (n:ℕ) (m:ℕ)

lemma int_mul (n m : ℤ) : integerPowers k (n+m) = integerPowers k n * integerPowers k m := by
  funext a
  exact zpow_add a.2 n m

lemma gmul_l (a : GLProduct k) (i : GI k) : PolyFun gc (fun x => gc (a*x) i) := by
  rcases i with ⟨b, (_|_), i,j⟩
  · change PolyFun gc (fun x => ((a b).val * (x b).val) i j)
    exact pl_mat (fun r s => pl_const gc ((a b).val r s)) (gvar b false) i j
  · change PolyFun gc (fun x => (↑((a b * x b)⁻¹) : Matrix (Fin b.1) (Fin b.1) k) i j)
    simp only [mul_inv_rev, Units.val_mul]
    exact pl_mat (gvar b true) (fun r s => pl_const gc (((a b)⁻¹).val r s)) i j

lemma gmul_r (a : GLProduct k) (i : GI k) : PolyFun gc (fun x => gc (x*a) i) := by
  rcases i with ⟨b, (_|_), i,j⟩
  · change PolyFun gc (fun x => ((x b).val * (a b).val) i j)
    exact pl_mat (gvar b false) (fun r s => pl_const gc ((a b).val r s)) i j
  · change PolyFun gc (fun x => (↑((x b * a b)⁻¹) : Matrix (Fin b.1) (Fin b.1) k) i j)
    simp only [mul_inv_rev, Units.val_mul]
    exact pl_mat (fun r s => pl_const gc (((a b)⁻¹).val r s)) (gvar b true) i j

lemma pos_van (x : MatrixProduct k) : x ∈ positiveCompletion k ↔
    vanish mc (Set.range (positivePowers k)) x := by
  let S : Subsemigroup (MatrixProduct k) := {
    carrier := {x | vanish mc (Set.range (positivePowers k)) x}
    mul_mem' := fun hx hy => van_mul hx hy
      (by rintro _ ⟨n,rfl⟩ _ ⟨m,rfl⟩; exact ⟨n+m,pos_mul n m⟩)
      (fun a i => pl_mat (fun r s => pl_const mc (a i.1 r s)) (mvar i.1) i.2.1 i.2.2)
      (fun a i => pl_mat (mvar i.1) (fun r s => pl_const mc (a i.1 r s)) i.2.1 i.2.2) }
  rw [positiveCompletion, Subsemigroup.mem_sInf]
  exact ⟨fun h => h S ⟨fun x hx p hp => hp x hx, van_closed mc _⟩,
    fun h S hS => van_min h hS.1 hS.2⟩

lemma int_van (x : GLProduct k) : x ∈ integerCompletion k ↔
    vanish gc (Set.range (integerPowers k)) x := by
  have hone : (1 : GLProduct k) ∈ Set.range (integerPowers k) := ⟨0, by funext a; exact zpow_zero a.2⟩
  let H : Subgroup (GLProduct k) := {
    carrier := {x | vanish gc (Set.range (integerPowers k)) x}
    one_mem' := fun p hp => hp _ hone
    mul_mem' := fun hx hy => van_mul hx hy
      (by rintro _ ⟨n,rfl⟩ _ ⟨m,rfl⟩; exact ⟨n+m,int_mul n m⟩) gmul_l gmul_r
    inv_mem' := fun hx => van_map hx
      (by rintro ⟨a,(_|_),i,j⟩; exact gvar a true i j; simpa [gc] using gvar a false i j)
      (by rintro _ ⟨z,rfl⟩; exact ⟨-z,by funext a; exact zpow_neg a.2 z⟩) }
  rw [integerCompletion, Subgroup.mem_sInf]
  exact ⟨fun h => h H ⟨fun x hx p hp => hp x hx, van_closed gc _⟩,
    fun h H hH => van_min h hH.1 hH.2⟩

lemma finite_tail {J : Type*} [Finite J] (v : ℤ → J → k)
    (hv : ∀ (w : ℤ) (j : J), PolyFun v (fun z => v (z+w) j))
    (p : MvPolynomial J k) (M : ℕ) (hp : ∀ z : ℤ, (M:ℤ) ≤ z → eval (v z) p = 0) :
    ∀ z : ℤ, eval (v z) p = 0 := by
  let I : ℕ → Ideal (MvPolynomial J k) := fun n => ⨅ z : {z : ℤ // (n:ℤ) ≤ z}, RingHom.ker (eval (v z))
  have hI (n : ℕ) (q : MvPolynomial J k) : q ∈ I n ↔ ∀ z : ℤ, (n:ℤ) ≤ z → eval (v z) q = 0 := by
    simp [I, RingHom.mem_ker, Subtype.forall]
  have hm : Monotone I := by
    intro n m h q hq
    exact (hI m q).2 fun z hz => (hI n q).1 hq z (le_trans (by exact_mod_cast h) hz)
  obtain ⟨N,hN⟩ := (monotone_stabilizes_iff_noetherian (R:=MvPolynomial J k) (M:=MvPolynomial J k)).mpr inferInstance ⟨I,hm⟩
  intro z
  obtain ⟨q,hq⟩ := pl_comp v v (fun t => t+(z-N)) (hv (z-N)) p
  have hqN : q ∈ I N := by
    rw [show I N = I (max N (M+(N-z).toNat)) from hN _ (le_max_left _ _)]
    apply (hI _ _).2
    intro t ht
    exact (hq t).trans (hp _ (by have hh : M+(N-z).toNat ≤ max N (M+(N-z).toNat) := le_max_right _ _; omega))
  have hh : eval (v ((N:ℤ)+(z-N))) p = 0 := (hq N).symm.trans ((hI N q).1 hqN N le_rfl)
  rwa [show (N:ℤ)+(z-N)=z by omega] at hh

lemma int_tail (p : MvPolynomial (GI k) k) (M : ℕ)
    (hp : ∀ z : ℤ, (M:ℤ) ≤ z → eval (gc (integerPowers k z)) p = 0) :
    ∀ z : ℤ, eval (gc (integerPowers k z)) p = 0 := by
  obtain ⟨n,f,_,q,rfl⟩ := MvPolynomial.exists_fin_rename p
  let J := Σ l : Fin n, Bool × Fin (f l).1.1 × Fin (f l).1.1
  let g : J → GI k := fun l => ⟨(f l.1).1,l.2⟩
  let h : Fin n → J := fun l => ⟨l,(f l).2⟩
  let v : ℤ → J → k := fun z l => gc (integerPowers k z) (g l)
  have hh (z : ℤ) : eval (gc (integerPowers k z)) (rename f q) = eval (v z) (rename h q) := by
    simp only [eval_rename]; rfl
  intro z
  rw [hh]
  apply finite_tail v _ (rename h q) M (fun t ht => (hh t).symm.trans (hp t ht))
  rintro w ⟨l,(_|_),i,j⟩
  · have hv (i j : Fin (f l).1.1) := pl_var v (⟨l,false,i,j⟩ : J)
    change PolyFun v (fun t => gc (integerPowers k (t+w)) (g ⟨l,false,i,j⟩))
    simp only [int_mul]
    exact pl_mat hv (fun r s => pl_const v ((integerPowers k w (f l).1).val r s)) i j
  · have hv (i j : Fin (f l).1.1) := pl_var v (⟨l,true,i,j⟩ : J)
    simp only [v, int_mul]
    change PolyFun v (fun t => (↑(((integerPowers k t) (f l).1 * (integerPowers k w) (f l).1)⁻¹) : Matrix _ _ k) i j)
    simp only [mul_inv_rev, Units.val_mul]
    exact pl_mat (fun r s => pl_const v (((integerPowers k w (f l).1)⁻¹).val r s)) hv i j

lemma fitComm {R : Type*} [CommRing R] [IsArtinianRing R] (a : R) :
    ∃ (e : R) (u : Rˣ) (N : ℕ), e * e = e ∧
      (∀ n : ℕ, a ^ n * e = e * (u : R) ^ n) ∧
      (∀ n : ℕ, N ≤ n → a ^ n = e * (u : R) ^ n) := by
  obtain ⟨N,hN⟩ := IsArtinian.range_smul_pow_stabilizes R a
  have hmem : a ^ N ∈ (a ^ N • (LinearMap.id : R →ₗ[R] R)).range := ⟨1, by simp⟩
  rw [hN (N+1) (Nat.le_succ _)] at hmem
  obtain ⟨b,hb⟩ := hmem
  change a ^ (N+1) * b = a ^ N at hb
  have h : a ^ N * (a * b) = a ^ N := by rw [pow_succ, mul_assoc] at hb; exact hb
  have hp (m : ℕ) : a ^ N * (a*b)^m = a ^ N := by
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ, ← mul_assoc, ih, h]
  let e := a^N * b^N
  have he : e * e = e := by
    calc
      e * e = (a ^ N * (a*b)^N) * b^N := by dsimp [e]; rw [mul_pow]; ring
      _ = e := by rw [hp]
  have hae : a^N * e = a^N := by simpa [e, mul_pow, mul_assoc] using hp N
  have hab : e * (a*b) = e := by
    calc
      e * (a*b) = (a^N * (a*b)) * b^N := by dsimp [e]; ring
      _ = e := by rw [h]
  let u : Rˣ := ⟨a*e+(1-e), b*e+(1-e), by
    linear_combination (a*b-a-b+1)*(he) + hab, by
    rw [mul_comm (b*e+(1-e))]; linear_combination (a*b-a-b+1)*(he) + hab⟩
  have hu : e * (u:R) = a*e := by change e * (a*e+(1-e)) = _; linear_combination (a-1)*he
  have hpow (n : ℕ) : a^n * e = e * (u:R)^n := by
    induction n with
    | zero => simp
    | succ n ih =>
      calc
        a^(n+1)*e = a^n * (a*e) := by rw [pow_succ,mul_assoc]
        _ = (a^n*e) * (u:R) := by rw [mul_assoc,hu]
        _ = e * (u:R)^(n+1) := by rw [ih,pow_succ,mul_assoc]
  refine ⟨e,u,N,he,hpow,?_⟩
  intro n hn
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [← hpow, pow_add, mul_right_comm, hae]

structure Fit {R : Type*} [Ring R] (a : R) where
  e : R
  u : Rˣ
  N : ℕ
  idem : e*e=e
  commu : Commute e (u:R)
  comma : Commute e a
  act : ∀ n : ℕ, a^n * e = e * (u:R)^n
  tail : ∀ n : ℕ, N ≤ n → a^n = e * (u:R)^n

noncomputable def mkFit {R : Type*} [Ring R] [Algebra k R] [Module.Finite k R] (a : R) : Fit a := by
  classical
  by_cases h : IsUnit a
  · exact ⟨1,h.unit,0,by simp,Commute.one_left _,Commute.one_left _,
      fun n => by simp, fun n _ => by simp⟩
  · let S := Algebra.adjoin k {a}
    letI : CommRing S := IsMulCommutative.instCommRing
    letI : IsArtinianRing S := IsArtinianRing.of_finite k S
    let b : S := ⟨a, Algebra.subset_adjoin (Set.mem_singleton a)⟩
    let h := fitComm b
    let e := h.choose
    let u := h.choose_spec.choose
    let N := h.choose_spec.choose_spec.choose
    have he : e * e = e := h.choose_spec.choose_spec.choose_spec.1
    have hp : ∀ n : ℕ, b^n*e = e*(u:S)^n := h.choose_spec.choose_spec.choose_spec.2.1
    have ht : ∀ n : ℕ, N ≤ n → b^n = e*(u:S)^n := h.choose_spec.choose_spec.choose_spec.2.2
    let f : S →+* R := S.val.toRingHom
    have hb : f b = a := rfl
    refine ⟨f e, Units.map f.toMonoidHom u,N, congrArg f he,
      (Commute.all e (u:S)).map f, (Commute.all e b).map f, ?_, ?_⟩
    · intro n
      change a^n * f e = f e * (f (u:S))^n
      simpa only [map_mul,map_pow,hb] using congrArg f (hp n)
    · intro n hn
      change a^n = f e * (f (u:S))^n
      simpa only [map_mul,map_pow,hb] using congrArg f (ht n hn)

lemma mkFit_unit {R : Type*} [Ring R] [Algebra k R] [Module.Finite k R] (u : Rˣ) :
    (mkFit (k:=k) (u:R)).e = 1 ∧ (mkFit (k:=k) (u:R)).u = u := by
  unfold mkFit
  split
  · exact ⟨rfl, Units.ext (IsUnit.unit_spec _)⟩
  · next h => exact (h u.isUnit).elim

lemma shiftPow {d : ℕ} (m : ℕ) (i j : Fin d) :
    ((Matrix.of (fun i j : Fin d => if j.val = i.val + 1 then (1:k) else 0)) ^ m) i j =
      if j.val = i.val + m then 1 else 0 := by
  classical
  induction m generalizing j with
  | zero => simp [Matrix.one_apply, Fin.ext_iff, eq_comm]
  | succ m ih =>
    rw [pow_succ, Matrix.mul_apply]
    simp only [Matrix.of_apply, ih]
    split_ifs with h
    · let b : Fin d := ⟨i.val + m, by have := j.isLt; omega⟩
      rw [Finset.sum_eq_single b]
      · simp [b]; omega
      · intro c _ hc
        have hne : c.val ≠ i.val + m := fun hh => hc (Fin.ext hh)
        simp [hne]
      · simp
    · apply Finset.sum_eq_zero
      intro b _
      by_cases hh : b.val = i.val + m
      · have : j.val ≠ b.val + 1 := by omega
        simp [this]
      · simp [hh]

def tag (n : ℕ+) : MI k :=
  ⟨⟨(n:ℕ)+1, Matrix.of (fun i j => if j.val = i.val+1 then (1:k) else 0)⟩,
    ⟨0, Nat.zero_lt_succ _⟩, ⟨n, Nat.lt_succ_self _⟩⟩

lemma tag_pos (n m : ℕ+) : mc (positivePowers k m) (tag n) = if m = n then 1 else 0 := by
  classical
  change ((Matrix.of (fun i j : Fin ((n:ℕ)+1) => if j.val = i.val + 1 then (1:k) else 0)) ^ (m:ℕ))
    ⟨0,Nat.zero_lt_succ _⟩ ⟨n,Nat.lt_succ_self _⟩ = _
  rw [shiftPow]
  have h : (n:ℕ) = (m:ℕ) ↔ m = n := ⟨fun h => Subtype.ext h.symm, fun h => congrArg Subtype.val h.symm⟩
  simp [h]

lemma pos_tag_zero {x : MatrixProduct k} (hx : vanish mc (Set.range (positivePowers k)) x)
    (hn : x ∉ Set.range (positivePowers k)) (n : ℕ+) : mc x (tag n) = 0 := by
  classical
  by_contra hz
  apply hn
  refine ⟨n, ?_⟩
  funext a i j
  let b : MI k := ⟨a,i,j⟩
  have H := hx (X (tag n) * (X b - C (mc (positivePowers k n) b))) (by
    rintro _ ⟨m,rfl⟩
    by_cases h : m = n <;> simp [tag_pos,h])
  simp only [map_mul, map_sub, eval_X, eval_C] at H
  exact (sub_eq_zero.mp ((mul_eq_zero.mp H).resolve_left hz)).symm

lemma pos_tail {x : MatrixProduct k} (hx : vanish mc (Set.range (positivePowers k)) x)
    (hn : x ∉ Set.range (positivePowers k)) (N : ℕ) (p : MvPolynomial (MI k) k)
    (hp : ∀ n : ℕ+, N ≤ (n:ℕ) → eval (mc (positivePowers k n)) p = 0) : eval (mc x) p = 0 := by
  classical
  induction N generalizing p with
  | zero => exact hx p (by rintro _ ⟨n,rfl⟩; exact hp n (Nat.zero_le _))
  | succ N ih =>
    by_cases H : 0 < N
    · let t : ℕ+ := ⟨N,H⟩
      have hq := ih ((1 - X (tag t)) * p) (by
        intro n hn'
        by_cases h : n = t
        · simp [tag_pos,h]
        · have ht : (n:ℕ) ≠ N := fun h' => h (Subtype.ext h')
          simp [hp n (by omega), tag_pos,h])
      simpa [pos_tag_zero hx hn t] using hq
    · exact ih p (fun n _ => hp n (by have hpos : 0 < (n:ℕ) := n.property; omega))

abbrev glmat (a : GLIndex k) : MatrixIndex k := ⟨a.1,a.2.val⟩
abbrev gin (a : GLIndex k) : GLIndex k := ⟨a.1,a.2⁻¹⟩
abbrev forget (i : GI k) : MI k :=
  ⟨⟨i.1.1,(if i.2.1 then i.1.2⁻¹ else i.1.2).val⟩, i.2.2.1, i.2.2.2⟩

lemma coord_pow (n : ℕ+) (i : GI k) :
    mc (positivePowers k n) (forget i) = gc (integerPowers k (n:ℕ)) i := by
  rcases i with ⟨a,(_|_),i,j⟩
  · change (a.2.val ^ (n:ℕ)) i j = (↑(a.2 ^ (n:ℤ)) : Matrix _ _ k) i j
    simp
  · change ((a.2⁻¹).val ^ (n:ℕ)) i j = (↑((a.2 ^ (n:ℤ))⁻¹) : Matrix _ _ k) i j
    simp

lemma read_aux (x : MatrixProduct k) (h : ∀ a : GLIndex k, x (glmat a) * x (glmat (gin a)) = 1) :
    ∀ a : GLIndex k, x (glmat (gin a)) * x (glmat a) = 1 := by
  rintro ⟨d,u⟩
  have hh := h (gin ⟨d,u⟩)
  change x ⟨d,(u⁻¹).val⟩ * x ⟨d,(u⁻¹⁻¹).val⟩ = 1 at hh
  rw [inv_inv] at hh
  exact hh

def readGL (x : MatrixProduct k) (h : ∀ a : GLIndex k, x (glmat a) * x (glmat (gin a)) = 1) : GLProduct k :=
  fun a => ⟨x (glmat a), x (glmat (gin a)), h a, read_aux x h a⟩

lemma read_coord (x : MatrixProduct k) (h) (i : GI k) : gc (readGL x h) i = mc x (forget i) := by
  rcases i with ⟨a,(_|_),i,j⟩ <;> rfl

lemma read_van (x : MatrixProduct k) (hx : vanish mc (Set.range (positivePowers k)) x) (h) :
    vanish gc (Set.range (integerPowers k)) (readGL x h) := by
  intro p hp
  rw [show gc (readGL x h) = mc x ∘ forget from funext (read_coord x h), ← eval_rename]
  apply hx
  rintro _ ⟨n,rfl⟩
  rw [eval_rename, show mc (positivePowers k n) ∘ forget = gc (integerPowers k (n:ℕ)) from funext (coord_pow n)]
  exact hp _ ⟨(n:ℕ),rfl⟩

lemma read_ok (x : MatrixProduct k) (hx : vanish mc (Set.range (positivePowers k)) x)
    (a : GLIndex k) : x (glmat a) * x (glmat (gin a)) = 1 := by
  ext i j
  apply van_transfer hx (pl_mat (mvar (glmat a)) (mvar (glmat (gin a))) i j) (pl_const mc _)
  rintro _ ⟨n,rfl⟩
  change (a.2.val ^ (n:ℕ) * (a.2⁻¹).val ^ (n:ℕ)) i j = _
  rw [← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, ← Units.val_mul, inv_pow, mul_inv_cancel]
  rfl

noncomputable abbrev fit (a : MatrixIndex k) : Fit a.2 := mkFit (k:=k) a.2
noncomputable abbrev base (a : MatrixIndex k) : GLIndex k := ⟨a.1,(fit a).u⟩
noncomputable def liftGL (g : GLProduct k) : MatrixProduct k := fun a => (fit a).e * (g (base a)).val

lemma lift_poly (i : MI k) : PolyFun gc (fun g => mc (liftGL g) i) :=
  pl_mat (fun r s => pl_const gc ((fit i.1).e r s)) (gvar (base i.1) false) i.2.1 i.2.2

lemma lift_at (a : MatrixIndex k) (n : ℕ+) (hn : (fit a).N ≤ (n:ℕ)) :
    liftGL (integerPowers k (n:ℕ)) a = positivePowers k n a := by
  simpa [liftGL, integerPowers, positivePowers, base] using ((fit a).tail n hn).symm

lemma lift_limit (g : GLProduct k) (hg : vanish gc (Set.range (integerPowers k)) g)
    (p : MvPolynomial (MI k) k) (N : ℕ)
    (hp : ∀ n : ℕ+, N ≤ (n:ℕ) → eval (mc (positivePowers k n)) p = 0) :
    eval (mc (liftGL g)) p = 0 := by
  classical
  obtain ⟨d,f,_,r,rfl⟩ := exists_fin_rename p
  obtain ⟨q,hq⟩ := pl_comp gc mc liftGL lift_poly (rename f r)
  let B := Finset.univ.sup (fun i : Fin d => (fit (f i).1).N)
  refine (hq g).symm.trans (hg q ?_)
  rintro _ ⟨z,rfl⟩
  apply int_tail q (max 1 (max N B)) _ z
  intro t ht
  have hN := le_max_left N B
  have hB := le_max_right N B
  have hmax := le_max_right 1 (max N B)
  have h1 := le_max_left 1 (max N B)
  let n : ℕ+ := ⟨t.toNat, by omega⟩
  have hn : ((n:ℕ):ℤ) = t := by change (t.toNat:ℤ) = t; omega
  have heq : mc (liftGL (integerPowers k t)) ∘ f = mc (positivePowers k n) ∘ f := by
    funext i
    have hi : (fit (f i).1).N ≤ B := Finset.le_sup (f := fun i => (fit (f i).1).N) (Finset.mem_univ i)
    have h : (fit (f i).1).N ≤ (n:ℕ) := by change _ ≤ t.toNat; omega
    exact congrArg (fun a => a (f i).2.1 (f i).2.2) (hn ▸ lift_at (f i).1 n h)
  calc
    eval (gc (integerPowers k t)) q = eval (mc (liftGL (integerPowers k t))) (rename f r) := hq _
    _ = eval (mc (positivePowers k n)) (rename f r) := by simp only [eval_rename, heq]
    _ = 0 := hp n (by change N ≤ t.toNat; omega)

lemma lift_mem (g : ↥(integerCompletion k)) : liftGL g.val ∈ positiveCompletion k := by
  apply (pos_van _).2
  intro p hp
  exact lift_limit _ ((int_van _).1 g.property) p 0 (fun n _ => hp _ ⟨n,rfl⟩)

lemma lift_tag (g : ↥(integerCompletion k)) (n : ℕ+) : mc (liftGL g.val) (tag n) = 0 := by
  classical
  simpa only [eval_X] using lift_limit _ ((int_van _).1 g.property) (X (tag n)) ((n:ℕ)+1) (by
    intro m hm
    have hne : m ≠ n := by intro h; subst m; omega
    simp [tag_pos,hne])

lemma lift_eval (g : GLProduct k) (a : GLIndex k) : liftGL g (glmat a) = (g a).val := by
  rcases a with ⟨d,u⟩
  obtain ⟨he,hu⟩ := mkFit_unit (k:=k) u
  change (mkFit (k:=k) u.val).e * (g ⟨d,(mkFit (k:=k) u.val).u⟩).val = (g ⟨d,u⟩).val
  rw [he,hu,one_mul]

lemma lift_read (x : MatrixProduct k) (hx : vanish mc (Set.range (positivePowers k)) x)
    (hn : x ∉ Set.range (positivePowers k)) : liftGL (readGL x (read_ok x hx)) = x := by
  funext a i j
  change ((fit a).e * x (glmat (base a))) i j = x a i j
  obtain ⟨q,hq⟩ := pl_sub (pl_mat (fun r s => pl_const mc ((fit a).e r s))
    (mvar (glmat (base a))) i j) (mvar a i j)
  apply sub_eq_zero.mp
  refine (hq x).symm.trans (pos_tail hx hn (fit a).N q ?_)
  intro n h
  exact (hq _).trans (sub_eq_zero.mpr (congrArg (fun A => A i j) ((fit a).tail n h).symm))

lemma lift_comm (g : ↥(integerCompletion k)) (a : MatrixIndex k) :
    Commute (fit a).e (g.val (base a)).val := by
  show (fit a).e * (g.val (base a)).val = (g.val (base a)).val * (fit a).e
  ext i j
  let e := (fit a).e
  obtain ⟨p,hp⟩ := pl_sub (pl_mat (fun r s => pl_const gc (e r s)) (gvar (base a) false) i j)
    (pl_mat (gvar (base a) false) (fun r s => pl_const gc (e r s)) i j)
  apply sub_eq_zero.mp
  refine (hp g.val).symm.trans ((int_van _).1 g.property p ?_)
  rintro _ ⟨z,rfl⟩
  apply int_tail p 0 _ z
  intro t ht
  let n := t.toNat
  have heq : (n:ℤ) = t := by dsimp [n]; omega
  have hzero : eval (gc (integerPowers k (n:ℤ))) p = 0 := by
    refine (hp _).trans (sub_eq_zero.mpr ?_)
    change (e * ((integerPowers k (n:ℤ)) (base a)).val) i j =
      (((integerPowers k (n:ℤ)) (base a)).val * e) i j
    simpa only [integerPowers, zpow_natCast, Units.val_pow_eq_pow_val] using
      congrArg (fun A => A i j) ((fit a).commu.pow_right n).eq
  rwa [heq] at hzero

lemma lift_mul (g h : ↥(integerCompletion k)) :
    liftGL (g*h).val = liftGL g.val * liftGL h.val := by
  funext a
  let e := (fit a).e
  let x := (g.val (base a)).val
  let y := (h.val (base a)).val
  have hc : e*x = x*e := (lift_comm g a).eq
  have he : e*e = e := (fit a).idem
  change e*(x*y) = (e*x)*(e*y)
  symm
  calc
    (e*x)*(e*y) = e*(x*e)*y := by simp only [mul_assoc]
    _ = e*(e*x)*y := by rw [← hc]
    _ = e*(x*y) := by rw [← mul_assoc e e x, he, mul_assoc]

lemma lift_left (n : ℕ+) (g : ↥(integerCompletion k)) :
    liftGL ((integerPoint k (n:ℕ))*g).val = positivePowers k n * liftGL g.val := by
  funext a
  change (fit a).e * (((fit a).u ^ (n:ℤ)).val * (g.val (base a)).val) =
    a.2 ^ (n:ℕ) * ((fit a).e * (g.val (base a)).val)
  rw [zpow_natCast, Units.val_pow_eq_pow_val, ← mul_assoc, ← mul_assoc, (fit a).act]

lemma lift_right (n : ℕ+) (g : ↥(integerCompletion k)) :
    liftGL (g*(integerPoint k (n:ℕ))).val = liftGL g.val * positivePowers k n := by
  funext a
  change (fit a).e * ((g.val (base a)).val * ((fit a).u ^ (n:ℤ)).val) =
    ((fit a).e * (g.val (base a)).val) * a.2 ^ (n:ℕ)
  rw [zpow_natCast, Units.val_pow_eq_pow_val, ← mul_assoc, (lift_comm g a).eq,
    mul_assoc, mul_assoc, ((fit a).comma.pow_right (n:ℕ)).eq, (fit a).act]

noncomputable def assemble : (ℕ+ ⊕ ↥(integerCompletion k)) → ↥(positiveCompletion k) :=
  Sum.elim (positivePoint k) (fun g => ⟨liftGL g.val,lift_mem g⟩)

lemma assemble_inj : Function.Injective (@assemble k _) := by
  classical
  rintro (n|g) (m|h) H
  · have he := congrArg (fun x : ↥(positiveCompletion k) => mc x.val (tag n)) H
    change mc (positivePowers k n) (tag n) = mc (positivePowers k m) (tag n) at he
    by_cases hh : m = n
    · simp [hh]
    · simp [tag_pos,hh] at he
  · have he := congrArg (fun x : ↥(positiveCompletion k) => mc x.val (tag n)) H
    change mc (positivePowers k n) (tag n) = mc (liftGL h.val) (tag n) at he
    simp [tag_pos,lift_tag] at he
  · have he := congrArg (fun x : ↥(positiveCompletion k) => mc x.val (tag m)) H
    change mc (liftGL g.val) (tag m) = mc (positivePowers k m) (tag m) at he
    simp [tag_pos,lift_tag] at he
  · congr 1
    apply Subtype.ext
    funext a
    apply Units.ext
    have he := congrArg (fun x : ↥(positiveCompletion k) => x.val (glmat a)) H
    change liftGL g.val (glmat a) = liftGL h.val (glmat a) at he
    simpa only [lift_eval] using he

lemma assemble_surj : Function.Surjective (@assemble k _) := by
  intro x
  by_cases hx : x.val ∈ Set.range (positivePowers k)
  · obtain ⟨n,hn⟩ := hx
    exact ⟨Sum.inl n,Subtype.ext hn⟩
  · have hv := (pos_van x.val).1 x.property
    let g := readGL x.val (read_ok x.val hv)
    exact ⟨Sum.inr ⟨g,(int_van g).2 (read_van x.val hv _)⟩, Subtype.ext (lift_read x.val hv hx)⟩

end OMA.S_mo_83769

open OMA.S_mo_83769

theorem OMA.solution : type_of% @OMA.S_mo_83769.main := by
  intro k hk ha
  classical
  refine ⟨Equiv.ofBijective assemble ⟨assemble_inj,assemble_surj⟩, fun _ => rfl, ?_⟩
  rintro (n|g) (m|h) <;> apply Subtype.ext
  · exact pos_mul n m
  · exact lift_left n h
  · exact lift_right m g
  · exact lift_mul g h
