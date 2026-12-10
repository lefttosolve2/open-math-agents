import OMAStatements.S_mo_73029
import Mathlib

-- Problem: mo-73029
-- Upstream: https://mathoverflow.net/questions/73029
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_73029
open OMA.S_mo_73029
noncomputable section

local instance (K : CommRingData) : CommRing K.E :=
  letI : Add K.E := ⟨K.add⟩
  letI : Zero K.E := ⟨K.zero⟩
  letI : Neg K.E := ⟨K.neg⟩
  letI : Mul K.E := ⟨K.mul⟩
  letI : One K.E := ⟨K.one⟩
  CommRing.ofMinimalAxioms K.add_assoc K.zero_add K.add_left_neg K.mul_assoc K.mul_comm K.one_mul K.mul_add

theorem sf {α : Type} [AddCommMonoid α] (n : Nat) (f : Fin n → α) :
    sumFin 0 (· + ·) n f = ∑ i, f i := by
  induction n with
  | zero => simp [sumFin]
  | succ n ih =>
    rw [sumFin, Fin.sum_univ_castSucc, ih]
    rfl

theorem dot_sum {d : Nat} (u v : Lattice d) : dot u v = ∑ i, u i * v i :=
  sf d _

theorem dot_add {d : Nat} (u v w : Lattice d) :
    dot (latAdd u v) w = dot u w + dot v w := by
  simp [dot_sum, latAdd, add_mul, Finset.sum_add_distrib]

theorem dot_sub {d : Nat} (u v w : Lattice d) :
    dot (latSub u v) w = dot u w - dot v w := by
  simp [dot_sum, latSub, sub_mul, Finset.sum_sub_distrib]

theorem dot_scale {d : Nat} (c : Int) (u v : Lattice d) :
    dot (fun i => c * u i) v = c * dot u v := by
  simp [dot_sum, Finset.mul_sum, mul_assoc]

theorem part1 (d : Nat) (σ : ToricCone d) (K : CommRingData) (F G : WeilDiv σ)
    (hc : IsCartier F) :
    ∃ res : GradedFreeRes σ K F, IsExactFreeRes res ∧
      (∀ m, Ext0IsoDivAt res G m (divSub G F)) ∧
      (∀ i m, i ≥ 1 → ExtVanishesAt res G i m) := by
  obtain ⟨u, hu⟩ := hc
  let t : Lattice d := fun i => -u i
  have ht (j : Fin σ.r) : dot t (σ.ray j) = -F j := by
    rw [← hu]
    simp [t, dot_sum, neg_mul, Finset.sum_neg_distrib]
  let r : GradedFreeRes σ K F :=
    { rk := fun n => if n = 0 then 1 else 0
      shift := fun _ _ => t
      aug := fun _ => K.one
      diff := fun _ _ _ => K.zero
      aug_valid := fun _ h => (h (fun j => (ht j).ge)).elim
      diff_valid := fun _ _ _ _ => rfl
      aug_comp_diff := fun b => Fin.elim0 b
      diff_comp_diff := fun n a b => by
        simp
        rfl }
  have hs (m : Lattice d) : InS σ (latSub m t) ↔ InDiv σ F m := by
    simp only [InS, InDiv, dot_sub, ht]
    exact forall_congr' (fun j => by omega)
  have hg (m : Lattice d) : InDiv σ G (latAdd m t) ↔ InDiv σ (divSub G F) m := by
    simp only [InDiv, dot_add, ht, divSub]
    exact forall_congr' (fun j => by omega)
  let z : Fin (r.rk 0) := ⟨0, by change 0 < 1; decide⟩
  have ez (a : Fin (r.rk 0)) : a = z := by
    apply Fin.ext
    have h := a.isLt
    change a.val < 1 at h
    change a.val = 0
    omega
  have ha (v : Fin (r.rk 0) → K.E) : augApply r v = v z := by
    change K.add K.zero (K.mul K.one (v z)) = v z
    rw [K.zero_add, K.one_mul]
  have h1 (n : Nat) : r.rk (n+1) = 0 := by simp [r]
  have he (n : Nat) (v w : Fin (r.rk (n+1)) → K.E) : v = w := by
    funext a
    exact (Fin.elim0 (h1 n ▸ a))
  refine ⟨r, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro m c hm
    exact ⟨fun _ => c, fun _ h => (h ((hs m).2 hm)).elim, ha _⟩
  · intro m v hv h
    refine ⟨fun _ => K.zero, fun _ _ => rfl, ?_⟩
    rw [ha] at h
    funext a
    have ea := ez a
    subst a
    exact h.symm
  · intro n m v hv h
    exact ⟨fun _ => K.zero, fun _ _ => rfl, he _ _ _⟩
  · intro m
    refine ⟨?_, ?_⟩
    · intro hm φ hφ
      funext a
      exact hφ.1 a (fun hh => hm ((hg m).1 hh))
    · intro hm
      refine ⟨fun _ => K.one, ⟨fun _ h => (h ((hg m).2 hm)).elim, he _ _ _⟩, ?_, ?_⟩
      · intro φ hφ
        refine ⟨φ z, ?_⟩
        funext a
        have ea := ez a
        rw [ea, K.mul_comm, K.one_mul]
      · intro c h
        have hh := congrFun h z
        rwa [K.mul_comm, K.one_mul] at hh
  · intro i m hi
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
    intro φ hφ
    refine ⟨fun _ => K.zero, fun _ _ => rfl, he _ _ _⟩

theorem part2a (d : Nat) (σ : ToricCone d) (K : CommRingData) (F G : WeilDiv σ)
    (res : GradedFreeRes σ K F) (u : Lattice d) (he : IsExactFreeRes res) :
    let H : WeilDiv σ := fun j => dot u (σ.ray j)
    ∃ res' : GradedFreeRes σ K (divAdd F H),
      IsExactFreeRes res' ∧
      (∀ i m, ExtVanishesAt res G i m ↔ ExtVanishesAt res' (divAdd G H) i m) ∧
      (∀ n m, ExtIsoRingAt res G n m ↔ ExtIsoRingAt res' (divAdd G H) n m) := by
  dsimp
  let H : WeilDiv σ := fun j => dot u (σ.ray j)
  have hd (D : WeilDiv σ) (m : Lattice d) :
      InDiv σ (divAdd D H) (latSub m u) ↔ InDiv σ D m := by
    simp only [InDiv, divAdd, dot_sub, H]
    exact forall_congr' (fun j => by omega)
  have hsub (a b : Lattice d) : latSub (latSub a u) (latSub b u) = latSub a b := by
    funext i
    simp [latSub]
  let r : GradedFreeRes σ K (divAdd F H) :=
    { rk := res.rk
      shift := fun n a => latSub (res.shift n a) u
      aug := res.aug
      diff := res.diff
      aug_valid := fun a h => res.aug_valid a (fun ha => h ((hd F _).2 ha))
      diff_valid := fun n a b h => res.diff_valid n a b (by rwa [hsub] at h)
      aug_comp_diff := res.aug_comp_diff
      diff_comp_diff := res.diff_comp_diff }
  have hf (n : Nat) (m : Lattice d) (v : Fin (res.rk n) → K.E) :
      InFreeDeg r n (latSub m u) v ↔ InFreeDeg res n m v := by
    simp only [InFreeDeg, r, hsub]
  have hh (n : Nat) (m : Lattice d) (v : Fin (res.rk n) → K.E) :
      InHomDeg r (divAdd G H) n m v ↔ InHomDeg res G n m v := by
    have e (a : Fin (res.rk n)) :
        latAdd m (r.shift n a) = latSub (latAdd m (res.shift n a)) u := by
      funext i
      simp [r, latAdd, latSub]
      omega
    simp only [InHomDeg, e, hd]
    rfl
  have hm (m : Lattice d) : latSub (latAdd m u) u = m := by
    funext i
    simp [latAdd, latSub]
  dsimp [H] at hh
  refine ⟨r, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro m c hc
    have h := he.1 (latAdd m u) c ((hd F _).1 (by rwa [hm]))
    obtain ⟨v, hv, hc⟩ := h
    refine ⟨v, ?_, hc⟩
    simpa only [hm] using (hf 0 (latAdd m u) v).2 hv
  · intro m v hv h
    obtain ⟨w, hw, heq⟩ := he.2.1 (latAdd m u) v ((hf 0 _ _).1 (by rwa [hm])) h
    refine ⟨w, ?_, heq⟩
    simpa only [hm] using (hf 1 (latAdd m u) w).2 hw
  · intro n m v hv h
    obtain ⟨w, hw, heq⟩ := he.2.2 n (latAdd m u) v ((hf _ _ _).1 (by rwa [hm])) h
    refine ⟨w, ?_, heq⟩
    simpa only [hm] using (hf (n+2) (latAdd m u) w).2 hw
  · intro i m
    cases i with
    | zero =>
      constructor <;> intro h φ hφ
      · exact h φ ⟨(hh 0 m φ).1 hφ.1, hφ.2⟩
      · exact h φ ⟨(hh 0 m φ).2 hφ.1, hφ.2⟩
    | succ n =>
      constructor <;> intro h φ hφ
      · obtain ⟨ψ, hψ, hq⟩ := h φ ⟨(hh (n+1) m φ).1 hφ.1, hφ.2⟩
        exact ⟨ψ, (hh n m ψ).2 hψ, hq⟩
      · obtain ⟨ψ, hψ, hq⟩ := h φ ⟨(hh (n+1) m φ).2 hφ.1, hφ.2⟩
        exact ⟨ψ, (hh n m ψ).1 hψ, hq⟩
  · intro n m
    have hc (φ : Fin (res.rk (n+1)) → K.E) :
        IsCocycle r (divAdd G H) (n+1) m φ ↔ IsCocycle res G (n+1) m φ :=
      and_congr (hh _ _ _) Iff.rfl
    have hb (φ : Fin (res.rk (n+1)) → K.E) :
        IsCoboundary r (divAdd G H) n m φ ↔ IsCoboundary res G n m φ := by
      constructor <;> rintro ⟨ψ, hψ, hq⟩
      · exact ⟨ψ, (hh n m ψ).1 hψ, hq⟩
      · exact ⟨ψ, (hh n m ψ).2 hψ, hq⟩
    constructor <;> rintro ⟨gen, hg, hs, hi⟩
    · refine ⟨gen, (hc _).2 hg, ?_, ?_⟩
      · intro φ hφ
        obtain ⟨c, h⟩ := hs φ ((hc _).1 hφ)
        exact ⟨c, (hb _).2 h⟩
      · intro c h
        exact hi c ((hb _).1 h)
    · refine ⟨gen, (hc _).1 hg, ?_, ?_⟩
      · intro φ hφ
        obtain ⟨c, h⟩ := hs φ ((hc _).2 hφ)
        exact ⟨c, (hb _).1 h⟩
      · intro c h
        exact hi c ((hb _).2 h)

theorem part2b (d : Nat) (σ : ToricCone d) (F G : WeilDiv σ) (h : IsStrictlyConvex σ) :
    ∃ H : WeilDiv σ, IsCartier H ∧ IsEffective (divAdd F H) ∧ IsEffective (divAdd G H) := by
  obtain ⟨u, hu⟩ := h
  let c : Int := ∑ j : Fin σ.r, (|F j| + |G j|)
  have hc (j : Fin σ.r) : |F j| + |G j| ≤ c :=
    Finset.single_le_sum (f := fun j => |F j| + |G j|) (fun i _ => by positivity) (Finset.mem_univ j)
  let t : Lattice d := fun i => c * u i
  refine ⟨fun j => dot t (σ.ray j), ⟨t, fun _ => rfl⟩, ?_, ?_⟩
  · intro j
    have h₁ := hc j
    have h₂ := hu j
    have h₃ := neg_abs_le (F j)
    have h₄ := abs_nonneg (G j)
    have h₅ : 0 ≤ c := by
      have := abs_nonneg (F j)
      have := abs_nonneg (G j)
      omega
    change 0 ≤ F j + dot t (σ.ray j)
    rw [dot_scale]
    nlinarith
  · intro j
    have h₁ := hc j
    have h₂ := hu j
    have h₃ := neg_abs_le (G j)
    have h₄ := abs_nonneg (F j)
    have h₅ : 0 ≤ c := by
      have := abs_nonneg (F j)
      have := abs_nonneg (G j)
      omega
    change 0 ≤ G j + dot t (σ.ray j)
    rw [dot_scale]
    nlinarith

theorem dot_ray (m : Lattice 3) (j : Fin conifoldCone.r) :
    dot m (conifoldCone.ray j) =
      if j.val = 0 then m 0 else if j.val = 1 then m 1
      else if j.val = 2 then m 0 + m 2 else m 1 + m 2 := by
  change Fin 4 at j
  fin_cases j <;> simp [dot_sum, Fin.sum_univ_three, conifoldCone, lat3]

theorem lat3_eta (m : Lattice 3) : lat3 (m 0) (m 1) (m 2) = m := by
  funext i
  fin_cases i <;> rfl

theorem part3a : IsStrictlyConvex conifoldCone ∧ ¬ IsCartier conifoldD1 ∧ ¬ IsCartier (divNeg conifoldD1) := by
  refine ⟨⟨lat3 1 1 0, ?_⟩, ?_, ?_⟩
  · intro j
    rw [dot_ray]
    change Fin 4 at j
    fin_cases j <;> decide
  · rintro ⟨m, hm⟩
    have h0 := hm ⟨0, by decide⟩
    have h1 := hm ⟨1, by decide⟩
    have h2 := hm ⟨2, by decide⟩
    have h3 := hm ⟨3, by decide⟩
    simp [dot_ray, conifoldD1] at h0 h1 h2 h3
    omega
  · rintro ⟨m, hm⟩
    have h0 := hm ⟨0, by decide⟩
    have h1 := hm ⟨1, by decide⟩
    have h2 := hm ⟨2, by decide⟩
    have h3 := hm ⟨3, by decide⟩
    simp [dot_ray, divNeg, conifoldD1] at h0 h1 h2 h3
    omega

def shift3 (n : Nat) (a : Fin 2) : Lattice 3 :=
  let k : Int := (n / 2 : Nat)
  if n % 2 = 0 then
    if a = 0 then lat3 (k+1) k 0 else lat3 (k+1) (k+1) (-1)
  else
    if a = 0 then lat3 (k+1) (k+1) 0 else lat3 (k+2) (k+1) (-1)

def div3 (x : Int) : WeilDiv conifoldCone := fun j => if j.val = 0 then x else 0

theorem div3_neg : div3 (-1) = divNeg conifoldD1 := by
  funext j
  change Fin 4 at j
  fin_cases j <;> rfl

theorem div3_pos : div3 1 = conifoldD1 := by
  funext j
  change Fin 4 at j
  fin_cases j <;> rfl

theorem div3_zero : div3 0 = fun _ => 0 := by
  funext j
  simp [div3]

theorem indiv3 (x : Int) (m : Lattice 3) :
    InDiv conifoldCone (div3 x) m ↔
      m 0 ≥ -x ∧ m 1 ≥ 0 ∧ m 0 + m 2 ≥ 0 ∧ m 1 + m 2 ≥ 0 := by
  constructor
  · intro h
    have h0 := h ⟨0, by decide⟩
    have h1 := h ⟨1, by decide⟩
    have h2 := h ⟨2, by decide⟩
    have h3 := h ⟨3, by decide⟩
    simpa [dot_ray, div3] using And.intro h0 (And.intro h1 (And.intro h2 h3))
  · intro h j
    rw [dot_ray]
    change Fin 4 at j
    fin_cases j <;> simp [div3] <;> omega

theorem ins3 (m : Lattice 3) :
    InS conifoldCone m ↔
      m 0 ≥ 0 ∧ m 1 ≥ 0 ∧ m 0 + m 2 ≥ 0 ∧ m 1 + m 2 ≥ 0 := by
  have h := indiv3 0 m
  rw [div3_zero] at h
  simpa [InDiv, InS] using h

theorem sh_even (k : Nat) :
    shift3 (2*k) 0 = lat3 ((k:Int)+1) k 0 ∧
    shift3 (2*k) 1 = lat3 ((k:Int)+1) ((k:Int)+1) (-1) := by
  have h : 2*k/2 = k := by omega
  have h' : 2*k%2 = 0 := by omega
  simp [shift3, h, h']

theorem sh_odd (k : Nat) :
    shift3 (2*k+1) 0 = lat3 ((k:Int)+1) ((k:Int)+1) 0 ∧
    shift3 (2*k+1) 1 = lat3 ((k:Int)+2) ((k:Int)+1) (-1) := by
  have h : (2*k+1)/2 = k := by omega
  simp [shift3, h]

theorem sh_next (n : Nat) (a b : Fin 2) :
    InS conifoldCone (latSub (shift3 (n+1) b) (shift3 n a)) := by
  have hn : n = 2*(n/2) ∨ n = 2*(n/2)+1 := by omega
  let k := n/2
  change n = 2*k ∨ n = 2*k+1 at hn
  rcases hn with h | h
  · rw [h]
    fin_cases a <;> fin_cases b <;>
      simp [sh_even, sh_odd, ins3, latSub, lat3]
  · have e : n+1 = 2*(k+1) := by omega
    rw [h, show 2*k+1+1 = 2*(k+1) by omega]
    fin_cases a <;> fin_cases b <;>
      simp [sh_even, sh_odd, ins3, latSub, lat3] <;> omega

abbrev res3 (K : CommRingData) : GradedFreeRes conifoldCone K (div3 (-1)) where
  rk := fun _ => 2
  shift := shift3
  aug := fun _ => K.one
  diff := fun _ a _ => if a = 0 then K.one else K.neg K.one
  aug_valid := by
    intro a h
    exfalso
    apply h
    fin_cases a <;> rw [indiv3] <;> decide
  diff_valid := fun n a b h => (h (sh_next n a b)).elim
  aug_comp_diff := by
    intro b
    change (0 : K.E) + 1 * 1 + 1 * (-1) = 0
    ring
  diff_comp_diff := by
    intro n a b
    fin_cases a
    · change (0 : K.E) + 1 * 1 + 1 * (-1) = 0
      ring
    · change (0 : K.E) + (-1) * 1 + (-1) * (-1) = 0
      ring

theorem aug3 (K : CommRingData) (v : Fin 2 → K.E) :
    augApply (res3 K) v = v 0 + v 1 := by
  change (0 : K.E) + 1 * v 0 + 1 * v 1 = _
  ring

theorem diff3 (K : CommRingData) (n : Nat) (v : Fin 2 → K.E) :
    diffApply (res3 K) n v 0 = v 0 + v 1 ∧
    diffApply (res3 K) n v 1 = -(v 0 + v 1) := by
  constructor
  · change (0 : K.E) + 1*v 0 + 1*v 1 = _
    ring
  · change (0 : K.E) + (-1)*v 0 + (-1)*v 1 = _
    ring

theorem codiff3 (K : CommRingData) (n : Nat) (v : Fin 2 → K.E) (a : Fin 2) :
    codiffApply (res3 K) n v a = v 0 - v 1 := by
  change (0 : K.E) + 1*v 0 + (-1)*v 1 = _
  ring

def free3 (n : Nat) (m : Lattice 3) (a : Fin 2) : Prop :=
  InS conifoldCone (latSub m (shift3 n a))

def hom3 (x : Int) (n : Nat) (m : Lattice 3) (a : Fin 2) : Prop :=
  InDiv conifoldCone (div3 x) (latAdd m (shift3 n a))

theorem freeMask (K : CommRingData) (n : Nat) (m : Lattice 3) (v : Fin 2 → K.E) :
    InFreeDeg (res3 K) n m v ↔ (¬ free3 n m 0 → v 0 = 0) ∧ (¬ free3 n m 1 → v 1 = 0) := by
  constructor
  · intro h
    exact ⟨h 0, h 1⟩
  · intro h a
    fin_cases a
    exact h.1
    exact h.2

theorem homMask (K : CommRingData) (x : Int) (n : Nat) (m : Lattice 3) (v : Fin 2 → K.E) :
    InHomDeg (res3 K) (div3 x) n m v ↔ (¬ hom3 x n m 0 → v 0 = 0) ∧ (¬ hom3 x n m 1 → v 1 = 0) := by
  constructor
  · intro h
    exact ⟨h 0, h 1⟩
  · intro h a
    fin_cases a
    exact h.1
    exact h.2

theorem free_even (k : Nat) (m : Lattice 3) :
    (free3 (2*k) m 0 ↔ m 0 ≥ (k:Int)+1 ∧ m 1 ≥ k ∧
      m 0+m 2 ≥ (k:Int)+1 ∧ m 1+m 2 ≥ k) ∧
    (free3 (2*k) m 1 ↔ m 0 ≥ (k:Int)+1 ∧ m 1 ≥ (k:Int)+1 ∧
      m 0+m 2 ≥ k ∧ m 1+m 2 ≥ k) := by
  constructor <;> simp [free3, sh_even, ins3, latSub, lat3] <;> omega

theorem free_odd (k : Nat) (m : Lattice 3) :
    (free3 (2*k+1) m 0 ↔ m 0 ≥ (k:Int)+1 ∧ m 1 ≥ (k:Int)+1 ∧
      m 0+m 2 ≥ (k:Int)+1 ∧ m 1+m 2 ≥ (k:Int)+1) ∧
    (free3 (2*k+1) m 1 ↔ m 0 ≥ (k:Int)+2 ∧ m 1 ≥ (k:Int)+1 ∧
      m 0+m 2 ≥ (k:Int)+1 ∧ m 1+m 2 ≥ k) := by
  constructor <;> simp [free3, sh_odd, ins3, latSub, lat3] <;> omega

theorem hom_even (x : Int) (k : Nat) (m : Lattice 3) :
    (hom3 x (2*k) m 0 ↔ m 0+(k:Int)+1 ≥ -x ∧ m 1+k ≥ 0 ∧
      m 0+m 2+k+1 ≥ 0 ∧ m 1+m 2+k ≥ 0) ∧
    (hom3 x (2*k) m 1 ↔ m 0+(k:Int)+1 ≥ -x ∧ m 1+k+1 ≥ 0 ∧
      m 0+m 2+k ≥ 0 ∧ m 1+m 2+k ≥ 0) := by
  constructor <;> simp [hom3, sh_even, indiv3, latAdd, lat3] <;> omega

theorem hom_odd (x : Int) (k : Nat) (m : Lattice 3) :
    (hom3 x (2*k+1) m 0 ↔ m 0+(k:Int)+1 ≥ -x ∧ m 1+k+1 ≥ 0 ∧
      m 0+m 2+k+1 ≥ 0 ∧ m 1+m 2+k+1 ≥ 0) ∧
    (hom3 x (2*k+1) m 1 ↔ m 0+(k:Int)+2 ≥ -x ∧ m 1+k+1 ≥ 0 ∧
      m 0+m 2+k+1 ≥ 0 ∧ m 1+m 2+k ≥ 0) := by
  constructor <;> simp [hom3, sh_odd, indiv3, latAdd, lat3] <;> omega

theorem free_base (m : Lattice 3) :
    InDiv conifoldCone (div3 (-1)) m ↔ free3 0 m 0 ∨ free3 0 m 1 := by
  have h := free_even 0 m
  rw [show 2*0 = 0 by rfl] at h
  rw [indiv3, h.1, h.2]
  omega

theorem free_step (n : Nat) (m : Lattice 3) :
    free3 n m 0 ∧ free3 n m 1 → free3 (n+1) m 0 ∨ free3 (n+1) m 1 := by
  obtain h | h : n = 2*(n/2) ∨ n = 2*(n/2)+1 := by omega
  · let k := n/2
    change n = 2*k at h
    rw [h, (free_even k m).1, (free_even k m).2, (free_odd k m).1, (free_odd k m).2]
    omega
  · let k := n/2
    change n = 2*k+1 at h
    rw [h, show 2*k+1+1 = 2*(k+1) by omega, (free_odd k m).1, (free_odd k m).2,
      (free_even (k+1) m).1, (free_even (k+1) m).2]
    omega

theorem ext_vec {α : Type} {v w : Fin 2 → α} (h0 : v 0 = w 0) (h1 : v 1 = w 1) : v = w := by
  funext a
  fin_cases a
  exact h0
  exact h1

theorem free_lift (K : CommRingData) (n : Nat) (m : Lattice 3) (c : K.E)
    (h : free3 n m 0 ∨ free3 n m 1) :
    ∃ v : Fin 2 → K.E, InFreeDeg (res3 K) n m v ∧ v 0 + v 1 = c := by
  rcases h with h | h
  · refine ⟨fun a => if a = 0 then c else 0, (freeMask K n m _).2 ⟨?_, ?_⟩, ?_⟩
    · exact fun hh => (hh h).elim
    · intro _
      simp
    · simp
  · refine ⟨fun a => if a = 1 then c else 0, (freeMask K n m _).2 ⟨?_, ?_⟩, ?_⟩
    · intro _
      simp
    · exact fun hh => (hh h).elim
    · simp

theorem free_exact_step (K : CommRingData) (n : Nat) (m : Lattice 3) (v : Fin 2 → K.E)
    (hv : InFreeDeg (res3 K) n m v) (hz : v 0 + v 1 = 0) :
    ∃ w : Fin 2 → K.E, InFreeDeg (res3 K) (n+1) m w ∧ diffApply (res3 K) n w = v := by
  classical
  have hh := (freeMask K n m v).1 hv
  have he : -(v 0) = v 1 := by linear_combination -hz
  by_cases h : free3 n m 0 ∧ free3 n m 1
  · obtain ⟨w, hw, hsum⟩ := free_lift K (n+1) m (v 0) (free_step n m h)
    refine ⟨w, hw, ext_vec ?_ ?_⟩
    · rw [(diff3 K n w).1, hsum]
    · rw [(diff3 K n w).2, hsum, he]
  · have h0 : v 0 = 0 := by
      by_cases h0 : free3 n m 0
      · have h1 := hh.2 (fun h1 => h ⟨h0, h1⟩)
        simpa [h1] using hz
      · exact hh.1 h0
    have h1 : v 1 = 0 := by simpa [h0] using hz
    refine ⟨fun _ => 0, (freeMask K _ _ _).2 ⟨fun _ => rfl, fun _ => rfl⟩, ext_vec ?_ ?_⟩
    · rw [(diff3 K n (fun _ => 0)).1, h0]
      simp
    · rw [(diff3 K n (fun _ => 0)).2, h1]
      simp

theorem exact3 (K : CommRingData) : IsExactFreeRes (res3 K) := by
  refine ⟨?_, ?_, ?_⟩
  · intro m c h
    obtain ⟨v, hv, hs⟩ := free_lift K 0 m c ((free_base m).1 h)
    exact ⟨v, hv, (aug3 K v).trans hs⟩
  · intro m v hv h
    exact free_exact_step K 0 m v hv ((aug3 K v).symm.trans h)
  · intro n m v hv h
    have hh := congrFun h (0 : Fin 2)
    exact free_exact_step K (n+1) m v hv ((diff3 K n v).1.symm.trans hh)

theorem cocycle3 (K : CommRingData) (x : Int) (n : Nat) (m : Lattice 3) (v : Fin 2 → K.E) :
    IsCocycle (res3 K) (div3 x) n m v ↔
      ((¬ hom3 x n m 0 → v 0 = 0) ∧ (¬ hom3 x n m 1 → v 1 = 0)) ∧ v 0 = v 1 := by
  constructor
  · intro h
    refine ⟨(homMask K x n m v).1 h.1, ?_⟩
    have e := (codiff3 K n v 0).symm.trans (congrFun h.2 (0 : Fin 2))
    exact sub_eq_zero.mp e
  · intro h
    refine ⟨(homMask K x n m v).2 h.1, ?_⟩
    funext a
    rw [codiff3, h.2]
    exact sub_self _

theorem boundary3 (K : CommRingData) (x : Int) (n : Nat) (m : Lattice 3) (c : K.E)
    (h : hom3 x n m 0 ∨ hom3 x n m 1) :
    IsCoboundary (res3 K) (div3 x) n m (fun _ => c) := by
  rcases h with h | h
  · refine ⟨fun a => if a = 0 then c else 0, (homMask K x n m _).2 ⟨?_, ?_⟩, ?_⟩
    · exact fun hh => (hh h).elim
    · intro _
      simp
    · funext a
      rw [codiff3]
      simp
  · refine ⟨fun a => if a = 1 then -c else 0, (homMask K x n m _).2 ⟨?_, ?_⟩, ?_⟩
    · intro _
      simp
    · exact fun hh => (hh h).elim
    · funext a
      rw [codiff3]
      simp

theorem boundary_zero3 (K : CommRingData) (x : Int) (n : Nat) (m : Lattice 3) :
    IsCoboundary (res3 K) (div3 x) n m (fun _ => K.zero) := by
  refine ⟨fun _ => K.zero, fun _ _ => rfl, ?_⟩
  funext a
  rw [codiff3]
  exact sub_self _

theorem vanish3 (K : CommRingData) (x : Int) (n : Nat) (m : Lattice 3)
    (h : hom3 x (n+1) m 0 ∧ hom3 x (n+1) m 1 → hom3 x n m 0 ∨ hom3 x n m 1) :
    ExtVanishesAt (res3 K) (div3 x) (n+1) m := by
  classical
  intro v hv
  have ⟨hs, he⟩ := (cocycle3 K x (n+1) m v).1 hv
  have e : v = fun _ => v 0 := ext_vec rfl he.symm
  rw [e]
  by_cases h' : hom3 x (n+1) m 0 ∧ hom3 x (n+1) m 1
  · exact boundary3 K x n m (v 0) (h h')
  · have hz : v 0 = 0 := by
      by_cases h0 : hom3 x (n+1) m 0
      · rw [he]
        exact hs.2 (fun h1 => h' ⟨h0,h1⟩)
      · exact hs.1 h0
    rw [hz]
    exact boundary_zero3 K x n m

theorem iso3 (K : CommRingData) (x : Int) (n : Nat) (m : Lattice 3)
    (h : hom3 x (n+1) m 0 ∧ hom3 x (n+1) m 1)
    (h' : ¬ (hom3 x n m 0 ∨ hom3 x n m 1)) :
    ExtIsoRingAt (res3 K) (div3 x) n m := by
  refine ⟨fun _ => K.one, (cocycle3 K x (n+1) m _).2 ⟨⟨?_, ?_⟩, rfl⟩, ?_, ?_⟩
  · exact fun hh => (hh h.1).elim
  · exact fun hh => (hh h.2).elim
  · intro φ hφ
    have he := ((cocycle3 K x (n+1) m φ).1 hφ).2
    refine ⟨φ 0, ?_⟩
    have e : (fun a => K.add (φ a) (K.neg (K.mul (φ 0) K.one))) = (fun _ => K.zero) := by
      apply ext_vec
      · change φ 0 + -(φ 0 * 1) = 0
        simp
      · change φ 1 + -(φ 0 * 1) = 0
        rw [he]
        simp
    rw [e]
    exact boundary_zero3 K x n m
  · rintro c ⟨ψ, hψ, he⟩
    have hh := (homMask K x n m ψ).1 hψ
    have h0 := hh.1 (fun hh => h' (Or.inl hh))
    have h1 := hh.2 (fun hh => h' (Or.inr hh))
    have hv := congrFun he (0 : Fin 2)
    rw [codiff3, h0, h1] at hv
    change (0 : K.E) - 0 = c * 1 at hv
    change c = (0 : K.E)
    simpa using hv.symm

theorem hom0_support (x : Int) (m : Lattice 3) :
    (hom3 x 0 m 0 ∧ hom3 x 0 m 1) ↔ InDiv conifoldCone (div3 (x+1)) m := by
  have h := hom_even x 0 m
  rw [show 2*0 = 0 by rfl] at h
  rw [h.1, h.2, indiv3]
  omega

theorem iso0_3 (K : CommRingData) (x : Int) (m : Lattice 3) :
    Ext0IsoDivAt (res3 K) (div3 x) m (div3 (x+1)) := by
  classical
  refine ⟨?_, ?_⟩
  · intro hn φ hφ
    have ⟨hs, he⟩ := (cocycle3 K x 0 m φ).1 hφ
    have hn' := fun h => hn ((hom0_support x m).1 h)
    have h0 : φ 0 = 0 := by
      by_cases h0 : hom3 x 0 m 0
      · rw [he]
        exact hs.2 (fun h1 => hn' ⟨h0,h1⟩)
      · exact hs.1 h0
    exact ext_vec h0 (he.symm.trans h0)
  · intro h
    have hh := (hom0_support x m).2 h
    refine ⟨fun _ => K.one, (cocycle3 K x 0 m _).2 ⟨⟨?_, ?_⟩, rfl⟩, ?_, ?_⟩
    · exact fun hn => (hn hh.1).elim
    · exact fun hn => (hn hh.2).elim
    · intro φ hφ
      have he := ((cocycle3 K x 0 m φ).1 hφ).2
      refine ⟨φ 0, ext_vec ?_ ?_⟩
      · change φ 0 = φ 0 * 1
        simp
      · change φ 1 = φ 0 * 1
        rw [he]
        simp
    · intro c h
      have he := congrFun h (0 : Fin 2)
      change c * 1 = 0 at he
      change c = (0 : K.E)
      simpa using he

theorem exceptional_odd (x : Int) (hx : -1 ≤ x ∧ x ≤ 1) (k : Nat) (m : Lattice 3) :
    ((hom3 x (2*k+1) m 0 ∧ hom3 x (2*k+1) m 1) ∧
      ¬ (hom3 x (2*k) m 0 ∨ hom3 x (2*k) m 1)) ↔
      x = 1 ∧ m = lat3 (-((k:Int)+2)) (-((k:Int)+1)) 1 := by
  have hm : m = lat3 (-((k:Int)+2)) (-((k:Int)+1)) 1 ↔
      m 0 = -((k:Int)+2) ∧ m 1 = -((k:Int)+1) ∧ m 2 = 1 := by
    constructor
    · intro h
      rw [h]
      exact ⟨rfl, rfl, rfl⟩
    · rintro ⟨h0,h1,h2⟩
      calc
        m = lat3 (m 0) (m 1) (m 2) := (lat3_eta m).symm
        _ = _ := by rw [h0, h1, h2]
  rw [(hom_odd x k m).1, (hom_odd x k m).2, (hom_even x k m).1, (hom_even x k m).2, hm]
  omega

theorem exceptional_even (x : Int) (hx : -1 ≤ x ∧ x ≤ 1) (k : Nat) (m : Lattice 3) :
    ((hom3 x (2*k+2) m 0 ∧ hom3 x (2*k+2) m 1) ∧
      ¬ (hom3 x (2*k+1) m 0 ∨ hom3 x (2*k+1) m 1)) ↔
      x = -1 ∧ m = lat3 (-((k:Int)+1)) (-((k:Int)+1)) 0 := by
  have hm : m = lat3 (-((k:Int)+1)) (-((k:Int)+1)) 0 ↔
      m 0 = -((k:Int)+1) ∧ m 1 = -((k:Int)+1) ∧ m 2 = 0 := by
    constructor
    · intro h
      rw [h]
      exact ⟨rfl, rfl, rfl⟩
    · rintro ⟨h0,h1,h2⟩
      calc
        m = lat3 (m 0) (m 1) (m 2) := (lat3_eta m).symm
        _ = _ := by rw [h0, h1, h2]
  rw [show 2*k+2 = 2*(k+1) by omega, (hom_even x (k+1) m).1, (hom_even x (k+1) m).2,
    (hom_odd x k m).1, (hom_odd x k m).2, hm]
  omega

theorem odd_vanish (K : CommRingData) (x : Int) (hx : -1 ≤ x ∧ x ≤ 1) (k : Nat)
    (m : Lattice 3) (h : ¬ (x = 1 ∧ m = lat3 (-((k:Int)+2)) (-((k:Int)+1)) 1)) :
    ExtVanishesAt (res3 K) (div3 x) (2*k+1) m := by
  apply vanish3
  intro hh
  by_contra hn
  exact h ((exceptional_odd x hx k m).1 ⟨hh, hn⟩)

theorem even_vanish (K : CommRingData) (x : Int) (hx : -1 ≤ x ∧ x ≤ 1) (k : Nat)
    (m : Lattice 3) (h : ¬ (x = -1 ∧ m = lat3 (-((k:Int)+1)) (-((k:Int)+1)) 0)) :
    ExtVanishesAt (res3 K) (div3 x) (2*k+2) m := by
  apply vanish3
  intro hh
  by_contra hn
  exact h ((exceptional_even x hx k m).1 ⟨hh, hn⟩)

theorem all_vanish0 (K : CommRingData) (i : Nat) (m : Lattice 3) (hi : 1 ≤ i) :
    ExtVanishesAt (res3 K) (div3 0) i m := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
  obtain h | h : n = 2*(n/2) ∨ n = 2*(n/2)+1 := by omega
  · rw [h]
    exact odd_vanish K 0 (by decide) (n/2) m (fun h => by omega)
  · rw [h]
    exact even_vanish K 0 (by decide) (n/2) m (fun h => by omega)

theorem part3b :
    ∀ K : CommRingData,
      ∃ res : GradedFreeRes conifoldCone K (div3 (-1)),
        IsExactFreeRes res ∧
        (∀ m, Ext0IsoDivAt res (div3 0) m (div3 1) ∧
          ∀ i, i ≥ 1 → ExtVanishesAt res (div3 0) i m) ∧
        (∀ m, Ext0IsoDivAt res (div3 (-1)) m (div3 0)) ∧
        (∀ k : Nat,
          (∀ m, ExtVanishesAt res (div3 (-1)) (2 * k + 1) m) ∧
          (∀ m, m ≠ lat3 (-(k + 1 : Int)) (-(k + 1 : Int)) 0 →
            ExtVanishesAt res (div3 (-1)) (2 * k + 2) m) ∧
          ExtIsoRingAt res (div3 (-1)) (2 * k + 1)
            (lat3 (-(k + 1 : Int)) (-(k + 1 : Int)) 0)) ∧
        (∀ k : Nat,
          (∀ m, ExtVanishesAt res (div3 1) (2 * k + 2) m) ∧
          (∀ m, m ≠ lat3 (-(k + 2 : Int)) (-(k + 1 : Int)) 1 →
            ExtVanishesAt res (div3 1) (2 * k + 1) m) ∧
          ExtIsoRingAt res (div3 1) (2 * k)
            (lat3 (-(k + 2 : Int)) (-(k + 1 : Int)) 1)) := by
  intro K
  refine ⟨res3 K, exact3 K, ?_, ?_, ?_, ?_⟩
  · intro m
    exact ⟨iso0_3 K 0 m, fun i hi => all_vanish0 K i m hi⟩
  · intro m
    exact iso0_3 K (-1) m
  · intro k
    refine ⟨?_, ?_, ?_⟩
    · intro m
      exact odd_vanish K (-1) (by decide) k m (fun h => by omega)
    · intro m hm
      exact even_vanish K (-1) (by decide) k m (fun h => hm h.2)
    · have h := (exceptional_even (-1) (by decide) k _).2 ⟨rfl, rfl⟩
      exact iso3 K (-1) (2*k+1) _ h.1 h.2
  · intro k
    refine ⟨?_, ?_, ?_⟩
    · intro m
      exact even_vanish K 1 (by decide) k m (fun h => by omega)
    · intro m hm
      exact odd_vanish K 1 (by decide) k m (fun h => hm h.2)
    · have h := (exceptional_odd 1 (by decide) k _).2 ⟨rfl, rfl⟩
      exact iso3 K 1 (2*k) _ h.1 h.2

end
end OMA.Aux_mo_73029

open OMA.Aux_mo_73029 in
theorem OMA.solution : type_of% @OMA.S_mo_73029.main := by
  refine ⟨part1, part2a, part2b, part3a, ?_⟩
  rw [← div3_neg, ← div3_pos, ← div3_zero]
  exact part3b
