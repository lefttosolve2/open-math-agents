import OMAStatements.S_mo_134083

/-!
# Sharp upper and lower chord bounds on convex boundaries

For a compact convex set K between the concentric disks of radii r and R,
transport the boundary of the larger disk down the nested sets
`convexHull ℝ (K ∪ closedBall 0 t)` by nearest-point projections. Compactness
of the families of finite trajectories supplies a transport at every real time.
The contraction inequality gives the upper bound. A comparison of the velocities
of two trajectories shows that their squared distance divided by `t²` decreases
as `t` increases. This gives the lower bound r for the very same parametrization.
Central symmetry identifies the circumradius with one half of the diameter.

Question by djoke, https://mathoverflow.net/questions/134083.
David Kalaj proved the upper bound alone in Theorem 4.9 of *On Lipschitz Mappings
of the Unit Circle onto a Convex Curve and Their Extension* (Filomat, 2015,
doi:10.2298/FIL1502263K). The project desk notes by strickvl prove both bounds
for the convex hull of a disk and a finite family of points on a common circle.
The proof here covers the full question for arbitrary symmetric convex bodies.
Statement registration by @strickvl. Proof credit: @jh005479-sudo.
-/

section
namespace SymmetricCurve
open Set Metric
open scoped InnerProductSpace

/-- The convex body swept out between the two prescribed radii. -/
def shell (K : Set ℂ) (t : ℝ) : Set ℂ := convexHull ℝ (K ∪ closedBall 0 t)

lemma shell_convex (K : Set ℂ) (t : ℝ) : Convex ℝ (shell K t) := convex_convexHull _ _
lemma base_subset (K : Set ℂ) (t : ℝ) : K ⊆ shell K t := subset_union_left.trans (subset_convexHull ..)
lemma disk_subset (K : Set ℂ) (t : ℝ) : closedBall 0 t ⊆ shell K t := subset_union_right.trans (subset_convexHull ..)
lemma shell_mono (K : Set ℂ) {s t : ℝ} (h : s ≤ t) : shell K s ⊆ shell K t :=
  convexHull_mono (union_subset_union_right _ (closedBall_subset_closedBall h))

lemma shell_rep {K : Set ℂ} (hK : Convex ℝ K) (hne : K.Nonempty) {t : ℝ} (ht : 0 ≤ t) {z : ℂ} :
    z ∈ shell K t ↔ ∃ A ∈ K, ∃ C ∈ closedBall (0 : ℂ) t, ∃ p : ℝ, p ∈ Icc 0 1 ∧ z = p • A + (1-p) • C := by
  rw [shell, hK.convexHull_union (convex_closedBall _ _) hne ⟨0, mem_closedBall_self ht⟩, mem_convexJoin]
  constructor
  · rintro ⟨A,hA,C,hC,p,q,hp,hq,hs, hz⟩
    exact ⟨A,hA,C,hC,p,⟨hp,by linarith⟩,by rw [← hz, show 1-p=q by linarith]⟩
  · rintro ⟨A,hA,C,hC,p,hp,rfl⟩
    exact ⟨A,hA,C,hC,p,1-p,hp.1,sub_nonneg.2 hp.2,by ring,rfl⟩

lemma shell_compact {K : Set ℂ} (hk : IsCompact K) (hK : Convex ℝ K) (hne : K.Nonempty) {t : ℝ} (ht : 0 ≤ t) :
    IsCompact (shell K t) := by
  let f : (ℂ × ℂ × ℝ) → ℂ := fun q => q.2.2 • q.1 + (1-q.2.2) • q.2.1
  have hf : Continuous f := by dsimp [f]; fun_prop
  have he : shell K t = f '' (K ×ˢ ((closedBall 0 t) ×ˢ Icc 0 1)) := by
    ext v; rw [shell_rep hK hne ht]; constructor
    · rintro ⟨A,hA,C,hC,p,hp,rfl⟩; exact ⟨(A,C,p),⟨hA,hC,hp⟩,rfl⟩
    · rintro ⟨⟨A,C,p⟩,⟨hA,hC,hp⟩,rfl⟩; exact ⟨A,hA,C,hC,p,hp,rfl⟩
  rw [he]
  exact (hk.prod ((isCompact_closedBall _ _).prod isCompact_Icc)).image hf

/-- No point of the frontier can lie inside a disk contained in the body. -/
lemma boundary_ball {S : Set ℂ} (hc : Convex ℝ S) {B A : ℂ} {t : ℝ} (hB : B ∈ frontier S)
    (hA : A ∈ S) (ht : closedBall (0 : ℂ) t ⊆ S) {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) :
    (1-p)*t ≤ ‖B-p • A‖ := by
  by_contra! hh
  have hpos : 0 < 1-p := by
    by_contra! he; have : 1-p=0 := le_antisymm he (sub_nonneg.2 hp'); rw [this,zero_mul] at hh; exact (norm_nonneg _).not_gt hh
  let g : ℂ → ℂ := fun z => (1-p)⁻¹ • (z-p • A)
  have hg : Continuous g := by dsimp [g]; fun_prop
  have hgB : g B ∈ ball (0 : ℂ) t := by
    rw [mem_ball,dist_zero_right]; change ‖(1-p)⁻¹ • (B - p • A)‖ < t
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hpos), ← div_eq_inv_mul, div_lt_iff₀ hpos]
    linarith
  apply hB.2
  apply interior_mono (s := g ⁻¹' ball 0 t) (fun z hz => ?_) (by rw [(isOpen_ball.preimage hg).interior_eq]; exact hgB)
  have hz' : g z ∈ S := ht (ball_subset_closedBall hz)
  have hconv := hc hA hz' hp hpos.le (show p+(1-p)=1 by ring)
  have hzid : p • A + (1-p) • g z = z := by
    dsimp only [g]; rw [smul_smul,mul_inv_cancel₀ hpos.ne',one_smul]; abel
  rwa [hzid] at hconv

lemma shell_near {K : Set ℂ} (hK : Convex ℝ K) (hne : K.Nonempty) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) {x : ℂ}
    (hx : x ∈ shell K t) : ∃ y ∈ shell K s, dist x y ≤ t-s := by
  obtain ⟨A,hA,C,hC,p,hp,rfl⟩ := (shell_rep hK hne (hs.trans hst)).1 hx
  by_cases ht : t = 0
  · have he := le_antisymm (hst.trans ht.le) hs; subst s; subst t
    exact ⟨_,(shell_rep hK hne le_rfl).2 ⟨A,hA,C,hC,p,hp,rfl⟩,by simp⟩
  have ht' : 0 < t := lt_of_le_of_ne (hs.trans hst) (Ne.symm ht)
  have hst' : s/t ≤ 1 := (div_le_one ht').2 hst
  have hC' : ‖C‖ ≤ t := by simpa using hC
  have hsC : (s/t) • C ∈ closedBall (0 : ℂ) s := by
    rw [mem_closedBall, dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_nonneg (div_nonneg hs ht'.le)]
    simpa [ht] using mul_le_mul_of_nonneg_left hC' (div_nonneg hs ht'.le)
  refine ⟨_,(shell_rep hK hne hs).2 ⟨A,hA,_,hsC,p,hp,rfl⟩,?_⟩
  rw [dist_eq_norm,add_sub_add_left_eq_sub,← smul_sub,show C - (s/t) • C = (1-s/t) • C by rw [sub_smul,one_smul],norm_smul,norm_smul,
    Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.2 hp.2),abs_of_nonneg (sub_nonneg.2 hst')]
  calc (1-p)*((1-s/t)*‖C‖) ≤ 1*((1-s/t)*t) := by gcongr; linarith [hp.1,hp.2]
       _ = t-s := by field_simp
end SymmetricCurve
end

section
/-! Chord inequalities for the boundary velocities of a convex hull of a disk and a convex body. -/
namespace SymmetricCurve
open scoped InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A support ball at any convex combination forces the sharp product bound for two boundary sites. -/
theorem site_sqrt {A B : E} {t : ℝ} (ht : 0 ≤ t) (hr : t ≤ ‖B‖) (hBA : ‖B‖ ≤ ‖A‖)
    (hball : ∀ p : ℝ, 0 ≤ p → p ≤ 1 → (1-p)*t ≤ ‖B-p • A‖) :
    ⟪A,B⟫_ℝ - t^2 ≤ Real.sqrt (‖A‖^2-t^2) * Real.sqrt (‖B‖^2-t^2) := by
  have hb : 0 ≤ ‖B‖^2 - t^2 := by nlinarith [norm_nonneg B]
  have ha : 0 ≤ ‖A‖^2 - t^2 := by nlinarith [norm_nonneg B, norm_nonneg A]
  have hs := mul_nonneg (Real.sqrt_nonneg (‖A‖^2-t^2)) (Real.sqrt_nonneg (‖B‖^2-t^2))
  by_cases h : ⟪A,B⟫_ℝ ≤ t^2
  · linarith
  let a := ‖A‖^2 - t^2
  let b := ⟪A,B⟫_ℝ - t^2
  have hba : b ≤ a := by
    have hi := real_inner_le_norm A B
    have hm := mul_le_mul_of_nonneg_left hBA (norm_nonneg A)
    dsimp [a,b]; nlinarith
  have hb' : 0 < b := sub_pos.mpr (lt_of_not_ge h)
  have ha' := hb'.trans_le hba
  have hp : 0 ≤ b/a := (div_pos hb' ha').le
  have hq : b/a ≤ 1 := (div_le_one ha').2 hba
  have hsq := pow_le_pow_left₀ (mul_nonneg (sub_nonneg.2 hq) ht) (hball (b/a) hp hq) 2
  rw [norm_sub_sq_real, real_inner_smul_right, real_inner_comm A B, norm_smul, Real.norm_eq_abs, abs_of_nonneg hp] at hsq
  field_simp [ne_of_gt ha'] at hsq
  have hlin : b^2 ≤ a * (‖B‖^2-t^2) := by
    apply le_of_mul_le_mul_left (a := a) _ ha'
    have he₁ : a = ‖A‖^2 - t^2 := rfl
    have he₂ : b = ⟪A,B⟫_ℝ - t^2 := rfl
    linarith only [hsq, congrArg (fun x : ℝ => b^2*x) he₁, congrArg (fun x : ℝ => 2*a*b*x) he₂]
  have hrhs : (Real.sqrt (‖A‖^2-t^2) * Real.sqrt (‖B‖^2-t^2))^2 = a * (‖B‖^2-t^2) := by rw [mul_pow, Real.sq_sqrt ha, Real.sq_sqrt hb]
  change b ≤ _
  nlinarith only [hlin,hrhs,hs,hb'.le]

/-- Scalar lower bound on the response `X - t V` of two moving tangent pieces. -/
theorem upper_scalar {aa bb ab t ca db cb da p q : ℝ}
    (hp : 0 ≤ p) (hq : 0 ≤ q)
    (ha : 0 ≤ aa-t^2) (hb : 0 ≤ bb-t^2)
    (hsite : ab-t^2 ≤ Real.sqrt (aa-t^2)*Real.sqrt (bb-t^2))
    (hca : (1-p)*(ca-t^2)=0) (hdb : (1-q)*(db-t^2)=0)
    (hcb : (1-p)*(cb-t^2) ≤ 0) (hda : (1-q)*(da-t^2) ≤ 0) :
    0 ≤ p*p*aa + p*(1-p)*ca - p*q*ab - p*(1-q)*da -
      (p*q*ab + q*(1-p)*cb - q*q*bb - q*(1-q)*db) := by
  have h₁ := mul_nonneg (mul_nonneg hp hq) (sub_nonneg.mpr hsite)
  have h₂ := mul_nonpos_of_nonneg_of_nonpos hq hcb
  have h₃ := mul_nonpos_of_nonneg_of_nonpos hp hda
  have h₄ := sq_nonneg (p*Real.sqrt (aa-t^2)-q*Real.sqrt (bb-t^2))
  have h₅ := congrArg (fun x : ℝ => p^2*x) (Real.sq_sqrt ha)
  have h₆ := congrArg (fun x : ℝ => q^2*x) (Real.sq_sqrt hb)
  have h₇ := congrArg (fun x : ℝ => p*x) hca
  have h₈ := congrArg (fun x : ℝ => q*x) hdb
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈]
end SymmetricCurve
end

section
namespace SymmetricCurve
open Set Metric
open scoped InnerProductSpace

/-- Metric projection onto a given nonempty compact convex set. -/
structure Projector (C : Set ℂ) where
  map : ℂ → ℂ
  mem : ∀ x, map x ∈ C
  normal : ∀ x z, z ∈ C → ⟪x-map x,z-map x⟫_ℝ ≤ 0

noncomputable def projector {C : Set ℂ} (hc : IsCompact C) (hv : Convex ℝ C) (hne : C.Nonempty) : Projector C := by
  classical
  choose f hf he using exists_norm_eq_iInf_of_complete_convex hne hc.isComplete hv
  exact ⟨f,hf,fun x => (norm_eq_iInf_iff_real_inner_le_zero hv (hf x)).1 (he x)⟩

lemma Projector.unique {C : Set ℂ} (P : Projector C) {x y : ℂ} (hy : y ∈ C)
    (h : ∀ z ∈ C, ⟪x-y,z-y⟫_ℝ ≤ 0) : P.map x = y := by
  have h₁ := h _ (P.mem x)
  have h₂ := P.normal x y hy
  have hh : ‖P.map x - y‖^2 ≤ 0 := by
    rw [norm_sub_sq_real]
    simp only [inner_sub_left,inner_sub_right,real_inner_self_eq_norm_sq] at h₁ h₂
    rw [real_inner_comm (P.map x) y] at h₁
    linarith
  exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (P.map x-y)]))

lemma Projector.fixes {C : Set ℂ} (P : Projector C) {z : ℂ} (hz : z ∈ C) : P.map z = z := by
  exact P.unique hz (by simp)

lemma Projector.short {C : Set ℂ} (P : Projector C) (x y : ℂ) : dist (P.map x) (P.map y) ≤ dist x y := by
  let a := P.map x
  let b := P.map y
  have h₁ : ⟪x-a,b-a⟫_ℝ ≤ 0 := P.normal x _ (P.mem y)
  have h₂ : ⟪y-b,a-b⟫_ℝ ≤ 0 := P.normal y _ (P.mem x)
  have hi : ‖a-b‖^2 ≤ ⟪x-y,a-b⟫_ℝ := by
    simp only [norm_sub_sq_real,inner_sub_left,inner_sub_right,real_inner_self_eq_norm_sq] at *
    rw [real_inner_comm a b] at h₂
    linarith
  have hj := hi.trans (real_inner_le_norm (x-y) (a-b))
  rw [dist_eq_norm,dist_eq_norm]
  change ‖a-b‖ ≤ ‖x-y‖
  by_cases h : ‖a-b‖=0
  · rw [h]; exact norm_nonneg _
  · apply le_of_mul_le_mul_right (a := ‖a-b‖) _ (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h)); nlinarith

lemma Projector.nearest {C : Set ℂ} (P : Projector C) {z : ℂ} (hz : z ∈ C) (x : ℂ) : dist x (P.map x) ≤ dist x z := by
  have he : x-z=(x-P.map x)-(z-P.map x) := by abel
  have hi := P.normal x z hz
  rw [dist_eq_norm,dist_eq_norm]
  apply nonneg_le_nonneg_of_sq_le_sq (norm_nonneg _)
  rw [← sq, ← sq, he]; nlinarith [norm_sub_sq_real (x-P.map x) (z-P.map x), sq_nonneg ‖z-P.map x‖]

lemma Projector.boundary {C D : Set ℂ} (P : Projector C) (hCD : C ⊆ D) {x : ℂ} (hx : x ∈ frontier D) :
    P.map x ∈ frontier C := by
  refine ⟨subset_closure (P.mem x),?_⟩
  intro h
  by_cases hxC : x ∈ C
  · rw [P.fixes hxC] at h; exact hx.2 (interior_mono hCD h)
  let d := x-P.map x
  have hd : d ≠ 0 := by intro h; exact hxC ((sub_eq_zero.mp h) ▸ P.mem x)
  have hn : 0 < ‖d‖ := norm_pos_iff.2 hd
  have hne := mem_interior_iff_mem_nhds.1 h
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.1 hne
  let a := ε/(2*‖d‖)
  have ha : 0<a := div_pos hε (mul_pos (by norm_num) hn)
  have hz : P.map x + a • d ∈ C := by
    apply hball; rw [mem_ball,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos ha]
    dsimp [a]; field_simp; nlinarith
  have hi := P.normal x _ hz
  rw [add_sub_cancel_left, real_inner_smul_right] at hi
  change a*⟪d,d⟫_ℝ ≤ 0 at hi
  rw [real_inner_self_eq_norm_sq] at hi
  exact (mul_pos ha (sq_pos_of_pos hn)).not_ge hi
end SymmetricCurve
end

section
open Set Metric
open scoped RealInnerProductSpace NNReal
namespace SymmetricCurve

/-- Every point of the inner boundary is the foot of an outward normal
from some point of the outer boundary. The outer set only needs to be bounded. -/
theorem exists_frontier_projection {C D : Set ℂ} (closedC : IsClosed C)
    (convC : Convex ℝ C) (intC : (interior C).Nonempty)
    (inc : C ⊆ D) (boundedD : Bornology.IsBounded D)
    {y : ℂ} (hy : y ∈ frontier C) :
    ∃ x ∈ frontier D, ∀ z ∈ C, ⟪x-y, z-y⟫ ≤ 0 := by
  obtain ⟨f, hf, support⟩ :=
    geometric_hahn_banach_of_nonempty_interior_point convC hy.2 intC
  let v : ℂ := (InnerProductSpace.toDual ℝ ℂ).symm f
  have hv : v ≠ 0 := by
    intro zero
    apply hf
    have eq := congrArg (InnerProductSpace.toDual ℝ ℂ) zero
    simpa [v] using eq
  have hn : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let ray (t : ℝ≥0) : ℂ := y+(t:ℝ) • v
  have rayCont : Continuous ray := by dsimp [ray]; fun_prop
  have starts : (ray ⁻¹' D).Nonempty := by
    refine ⟨0, ?_⟩
    change y+(0:ℝ) • v ∈ D
    simpa using inc (closedC.frontier_subset hy)
  obtain ⟨b, hb, ballBound⟩ := boundedD.subset_ball_lt 0 y
  let far : ℝ≥0 := ⟨b/‖v‖, by positivity⟩
  have ends : ray ⁻¹' D ≠ univ := by
    intro all
    have mem : far ∈ ray ⁻¹' D := all ▸ mem_univ far
    have lt := ballBound mem
    change dist (y+(far:ℝ) • v) y < b at lt
    have formula (s : ℝ) (hs : 0 ≤ s) : dist (y+s • v) y = s*‖v‖ := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs]
    apply (lt_irrefl b)
    calc
      b = (b/‖v‖)*‖v‖ := (div_mul_cancel₀ b hn.ne').symm
      _ = dist (y+(far:ℝ) • v) y := (formula (far:ℝ) far.2).symm
      _ < b := lt
  obtain ⟨t, ht⟩ := nonempty_frontier_iff.mpr ⟨starts,ends⟩
  refine ⟨ray t, rayCont.frontier_preimage_subset D ht, ?_⟩
  intro z hz
  change ⟪y+(t:ℝ) • v-y, z-y⟫ ≤ 0
  rw [add_sub_cancel_left, real_inner_smul_left]
  apply mul_nonpos_of_nonneg_of_nonpos t.2
  change ⟪(InnerProductSpace.toDual ℝ ℂ).symm f, z-y⟫ ≤ 0
  rw [InnerProductSpace.toDual_symm_apply, map_sub]
  exact sub_nonpos.mpr (support z hz)

end SymmetricCurve
end

section
namespace SymmetricCurve
open Set Filter Topology

/-- Properties preserved under composition of nearest-point projections at a finite list of times. -/
structure Transfer {T : Type*} (C B : T → Set ℂ) (c : T → ℝ) (s t : T) (f : ℂ → ℂ) : Prop where
  maps : MapsTo f (B t) (B s)
  onto : SurjOn f (B t) (B s)
  short : ∀ x ∈ B t, ∀ y ∈ B t, dist (f x) (f y) ≤ dist x y
  travel : ∀ x ∈ B t, dist (f x) x ≤ c t-c s
  fejer : ∀ x ∈ B t, ∀ y ∈ C s, dist (f x) y ≤ dist x y

private theorem transfer_id {T : Type*} {C B : T → Set ℂ} {c : T → ℝ} (t : T) : Transfer C B c t t id := by
  exact ⟨fun _ hx=>hx, fun x hx => ⟨x,hx,rfl⟩,fun _ _ _ _=>le_rfl,by simp,fun _ _ _ _=>le_rfl⟩

variable {T : Type*} [LinearOrder T] [OrderTop T] [OrderBot T]
private structure Trace (C B : T → Set ℂ) (c : T → ℝ) (D : Finset T) (F : T → B ⊤ → ℂ) : Prop where
  start : ∀ x, F ⊤ x = x
  level : ∀ t ∈ insert ⊤ D, range (F t) = B t
  spatial : ∀ t ∈ insert ⊤ D, ∀ x y, dist (F t x) (F t y) ≤ dist (x : ℂ) (y : ℂ)
  time : ∀ s ∈ insert ⊤ D, ∀ t ∈ insert ⊤ D, s ≤ t → ∀ x, dist (F s x) (F t x) ≤ c t-c s
  fejer : ∀ s ∈ insert ⊤ D, ∀ t ∈ insert ⊤ D, s ≤ t → ∀ x, ∀ y ∈ C s, dist (F s x) y ≤ dist (F t x) y

omit [OrderBot T] in
private theorem finite_transport {C B : T → Set ℂ} {c : T → ℝ} (monoC : Monotone C)
    (step : ∀ s t, s ≤ t → ∃ f, Transfer C B c s t f) (D : Finset T) : ∃ F, Trace C B c D F := by
  classical
  induction D using Finset.induction_on_min with
  | empty =>
    refine ⟨fun _ x => x.val, fun _ => rfl, ?_, ?_, ?_, ?_⟩
    · simp [Subtype.range_coe_subtype]
    · simp
    · simp
    · simp
  | insert a S hlt ih =>
    obtain ⟨F,hF⟩ := ih
    by_cases hat : a = ⊤
    · subst a; refine ⟨F,hF.start,?_,?_,?_,?_⟩
      · simpa only [Finset.insert_idem] using hF.level
      · simpa only [Finset.insert_idem] using hF.spatial
      · simpa only [Finset.insert_idem] using hF.time
      · simpa only [Finset.insert_idem] using hF.fejer
    let D := insert (⊤ : T) S
    have hD : D.Nonempty := Finset.insert_nonempty _ _
    let b := D.min' hD
    have hb : b ∈ D := D.min'_mem hD
    have ha : ∀ t ∈ D, a < t := by
      intro t ht; rcases Finset.mem_insert.mp ht with rfl | ht
      · exact lt_top_iff_ne_top.2 hat
      · exact hlt t ht
    have hab := (ha b hb).le
    obtain ⟨f,hf⟩ := step a b hab
    let G : T → B ⊤ → ℂ := fun t => if t=a then f ∘ F b else F t
    have ga (x) : G a x=f (F b x) := by simp [G]
    have go {t : T} (h : t∈D) (x) : G t x=F t x := by simp [G,(ha t h).ne']
    have mb (x) : F b x ∈ B b := hF.level b hb ▸ mem_range_self x
    have casesT {t : T} (h : t ∈ insert ⊤ (insert a S)) : t=a ∨ t∈D := by simpa [D,Finset.mem_insert,or_left_comm] using h
    refine ⟨G,fun x => (go (Finset.mem_insert_self _ _) x).trans (hF.start x), ?_, ?_, ?_, ?_⟩
    · intro t ht; rcases casesT ht with rfl | h
      · ext y; constructor
        · rintro ⟨x,rfl⟩; rw [ga]; exact hf.maps (mb _)
        · intro hy; obtain ⟨z,hz,rfl⟩ := hf.onto hy
          rw [← hF.level b hb] at hz; rcases hz with ⟨x,rfl⟩; exact ⟨x,ga x⟩
      · simpa only [funext (go h)] using hF.level t h
    · intro t ht x y; rcases casesT ht with rfl | h
      · rw [ga,ga]; exact (hf.short _ (mb _) _ (mb _)).trans (hF.spatial b hb _ _)
      · rw [go h,go h]; exact hF.spatial t h x y
    · intro s hs t ht hst x; rcases casesT hs with rfl | hs <;> rcases casesT ht with rfl | ht
      · simp
      · rw [ga,go ht]; have h₁ := hf.travel _ (mb x)
        have h₂ := hF.time b hb t ht (D.min'_le _ ht) x
        linarith [dist_triangle (f (F b x)) (F b x) (F t x)]
      · exact False.elim ((ha s (by assumption)).not_ge hst)
      · rw [go hs,go ht]; exact hF.time s hs t ht hst x
    · intro s hs t ht hst x y hy; rcases casesT hs with rfl | hs <;> rcases casesT ht with rfl | ht
      · rfl
      · rw [ga,go ht]; exact (hf.fejer _ (mb x) y hy).trans (hF.fejer b hb t ht (D.min'_le _ ht) x y (monoC hab hy))
      · exact False.elim ((ha s (by assumption)).not_ge hst)
      · rw [go hs,go ht]; exact hF.fejer s hs t ht hst x y hy

/-- Compactness of all finite projection trajectories, with labels for both boundary components. -/
theorem continuous_transport {C B : T → Set ℂ} {c : T → ℝ} (monoC : Monotone C)
    (compact : ∀ t, IsCompact (B t)) (step : ∀ s t, s ≤ t → ∃ f, Transfer C B c s t f) :
    ∃ F : T → (B ⊤ ⊕ B ⊥) → ℂ,
      (∀ t x, F t x ∈ B t) ∧ (∀ x, F ⊤ (.inl x) = x.val) ∧ (∀ y, F ⊥ (.inr y) = y.val) ∧
      (∀ t x y, dist (F t x) (F t y) ≤ dist (F ⊤ x) (F ⊤ y)) ∧
      (∀ s t, s ≤ t → ∀ x, dist (F s x) (F t x) ≤ c t-c s) ∧
      (∀ s t, s ≤ t → ∀ x, ∀ y ∈ C s, dist (F s x) y ≤ dist (F t x) y) := by
  classical
  let U : Ultrafilter (Finset T) := Ultrafilter.of atTop
  have present (t:T) : ∀ᶠ D : Finset T in U, t ∈ D := by
    apply (Ultrafilter.of_le (atTop : Filter (Finset T)))
    filter_upwards [eventually_ge_atTop ({t} : Finset T)] with D h using h (Finset.mem_singleton_self t)
  choose G hg using fun D : Finset T => finite_transport monoC step (insert ⊥ D)
  have pre (D : Finset T) (y : B ⊥) : ∃ x, G D ⊥ x = y.val := by
    have h := hg D |>.level ⊥ (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)); change y.val ∈ range (G D ⊥); rw [h]; exact y.prop
  let label (D : Finset T) : (B ⊤ ⊕ B ⊥) → B ⊤ := Sum.elim id (fun y => (pre D y).choose)
  let H (t : T) (x : B ⊤ ⊕ B ⊥) (D : Finset T) := G D t (label D x)
  have level (t:T) : ∀ᶠ D : Finset T in U, t ∈ insert ⊤ (insert ⊥ D) :=
    (present t).mono fun D h => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h)
  have limits (t:T) (x : B ⊤ ⊕ B ⊥) : ∃ z ∈ B t, Tendsto (H t x) U (𝓝 z) := by
    apply (compact t).ultrafilter_le_nhds' (U.map (H t x))
    exact (level t).mono fun D ht => (hg D).level t ht ▸ mem_range_self _
  choose F hmem hlim using limits
  refine ⟨F,hmem,?_,?_,?_,?_,?_⟩
  · intro x; apply tendsto_nhds_unique (hlim _ _); apply tendsto_const_nhds.congr'
    exact Eventually.of_forall fun D => ((hg D).start x).symm
  · intro y; apply tendsto_nhds_unique (hlim _ _); apply tendsto_const_nhds.congr'
    exact Eventually.of_forall fun D => (pre D y).choose_spec.symm
  · intro t x y; apply le_of_tendsto_of_tendsto ((hlim t x).dist (hlim t y)) ((hlim ⊤ x).dist (hlim ⊤ y))
    filter_upwards [level t] with D ht
    simpa only [H,(hg D).start] using (hg D).spatial t ht (label D x) (label D y)
  · intro s t hst x; apply le_of_tendsto ((hlim s x).dist (hlim t x))
    filter_upwards [level s,level t] with D hs ht using (hg D).time s hs t ht hst (label D x)
  · intro s t hst x y hy
    apply le_of_tendsto_of_tendsto ((hlim s x).dist tendsto_const_nhds) ((hlim t x).dist tendsto_const_nhds)
    filter_upwards [level s,level t] with D hs ht using (hg D).fejer s hs t ht hst (label D x) y hy
end SymmetricCurve
end

section
namespace SymmetricCurve
open Set Metric
open scoped InnerProductSpace

lemma shell_step {K : Set ℂ} (hk : IsCompact K) (hc : Convex ℝ K) (hne : K.Nonempty)
    {r R : ℝ} (hr : 0<r) (s t : Icc r R) (hst : s≤t) :
    ∃ f, Transfer (fun u : Icc r R => shell K u) (fun u : Icc r R => frontier (shell K u))
      (fun u : Icc r R => (u : ℝ)) s t f := by
  have hs := hr.trans_le s.property.1
  have ht := hs.trans_le hst
  have cs := shell_compact hk hc hne hs.le
  have ct := shell_compact hk hc hne ht.le
  have inc := shell_mono K (s := (s : ℝ)) (t := (t : ℝ)) hst
  let P := projector cs (shell_convex K s) (hne.mono (base_subset K s))
  have intC : (0 : ℂ) ∈ interior (shell K s) := by
    apply interior_mono (disk_subset _ _); rw [interior_closedBall _ hs.ne']; exact mem_ball_self hs
  refine ⟨P.map, fun _ hx => P.boundary inc hx, ?_, fun x _ y _ => P.short x y, ?_, ?_⟩
  · intro y hy
    obtain ⟨x,hx,hn⟩ := exists_frontier_projection cs.isClosed (shell_convex K s) ⟨0,intC⟩ inc ct.isBounded hy
    exact ⟨x,hx,P.unique (cs.isClosed.frontier_subset hy) hn⟩
  · intro x hx
    obtain ⟨z,hz,hd⟩ := shell_near hc hne hs.le hst (ct.isClosed.frontier_subset hx)
    exact (dist_comm x (P.map x)) ▸ (P.nearest hz x).trans hd
  · intro x hx y hy
    simpa only [P.fixes hy] using P.short x y
end SymmetricCurve
end

section
namespace SymmetricCurve
open Set Metric Filter Topology
open scoped InnerProductSpace

structure Motion (S : Set ℂ) (t : ℝ) (x v : ℂ) where
  A : ℂ
  C : ℂ
  p : ℝ
  hp : p ∈ Icc 0 1
  fixed : A ∈ frontier S
  point : x = p • A + (1-p) • C
  speed : t • v = (1-p) • C
  tangent : (1-p)*(⟪C,A⟫_ℝ-t^2)=0
  support : ∀ z ∈ S, (1-p)*(⟪C,z⟫_ℝ-t^2) ≤ 0

private theorem right_slope {f : ℝ → ℝ} {t R w : ℝ} (ht : t<R)
    (h : HasDerivAt f w t) (fej : ∀ s, t ≤ s → s ≤ R → f t ≤ f s) : 0 ≤ w := by
  apply ge_of_tendsto ((hasDerivAt_iff_tendsto_slope_left_right.1 h).2)
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds ht)] with s hs hsR
  have hts : t<s := hs
  simpa only [slope, vsub_eq_sub, smul_eq_mul] using mul_nonneg (inv_nonneg.2 (sub_nonneg.2 hts.le)) (sub_nonneg.2 (fej s hts.le (le_of_lt hsR)))

private theorem left_const {X : ℝ → ℂ} {t r : ℝ} {v : ℂ} (ht : r<t) (h : HasDerivAt X v t)
    (sta : ∀ s, r ≤ s → s ≤ t → X s = X t) : v = 0 := by
  have he : (fun _ : ℝ => (0:ℂ)) =ᶠ[𝓝[<] t] slope X t := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds ht)] with s hs hsr
    simp [slope,sta s (le_of_lt hsr) (le_of_lt hs)]
  exact tendsto_nhds_unique (hasDerivAt_iff_tendsto_slope_left_right.1 h).1 (tendsto_const_nhds.congr' he)

private theorem aligned {C v : ℂ} {t q : ℝ} (ht : 0<t) (hq : 0<q)
    (hC : ‖C‖=t) (hCv : ⟪C,v⟫_ℝ=q*t)
    (supp : ∀ z ∈ closedBall (0:ℂ) t, ⟪z,v⟫_ℝ ≤ ⟪C,v⟫_ℝ) : t • v = q • C := by
  have hv : v ≠ 0 := by rintro rfl; rw [inner_zero_right] at hCv; exact (mul_pos hq ht).ne' hCv.symm
  have hnv := norm_pos_iff.mpr hv
  let z := (t/‖v‖) • v
  have hz : z ∈ closedBall (0:ℂ) t := by
    simp only [z,mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos (div_pos ht hnv)]
    rw [div_mul_cancel₀ _ hnv.ne']
  have hhi := supp z hz
  rw [show ⟪z,v⟫_ℝ=t*‖v‖ by
    rw [show z=(t/‖v‖) • v from rfl,real_inner_smul_left,real_inner_self_eq_norm_sq]; field_simp] at hhi
  have hlo := real_inner_le_norm C v
  rw [hC] at hlo
  have hn : ‖v‖=q := by nlinarith
  have he : ⟪C,v⟫_ℝ = ‖C‖*‖v‖ := by rw [hC,hn,hCv]; ring
  simpa only [hC,hn] using (inner_eq_norm_mul_iff_real.1 he).symm

lemma identify_motion {K : Set ℂ} (hc : Convex ℝ K) (hne : K.Nonempty) {r R t : ℝ} (hr : 0<r) (ht : t∈Ioo r R)
    {X : ℝ → ℂ} {v : ℂ} (hX : ∀ s ∈ Icc r R, X s ∈ frontier (shell K s))
    (hD : HasDerivAt X v t)
    (fej : ∀ s ∈ Icc r R, ∀ u ∈ Icc r R, s≤u → ∀ y ∈ shell K s, dist (X s) y ≤ dist (X u) y)
    (hclosed : IsClosed (shell K t)) : Nonempty (Motion (shell K t) t (X t) v) := by
  have ht' := hr.trans ht.1
  have inI : t ∈ Icc r R := ⟨ht.1.le,ht.2.le⟩
  have bx := hX t inI
  by_cases hkX : X t ∈ K
  · have hv := left_const ht.1 hD fun s hs hst => dist_eq_zero.1 <| le_antisymm (by
        simpa using fej s ⟨hs,hst.trans ht.2.le⟩ t inI hst (X t) (base_subset K s hkX)) (dist_nonneg)
    exact ⟨⟨X t,0,1,⟨zero_le_one,le_rfl⟩,bx,by simp,by simp [hv],by simp,by simp⟩⟩
  obtain ⟨A,hA,C,hC,p,hp,hx⟩ := (shell_rep hc hne ht'.le).1 (hclosed.frontier_subset bx)
  have hq : 0<1-p := by
    by_contra! h; have he : p=1 := by linarith [hp.2]
    have heX : X t=A := by simpa [he] using hx
    exact hkX (heX ▸ hA)
  have hnorm : ‖C‖=t := by
    have hbb := boundary_ball (shell_convex K t) bx (base_subset K t hA) (disk_subset K t) hp.1 hp.2
    rw [hx,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos hq] at hbb
    have hb : ‖C‖≤t := by simpa using hC
    exact le_antisymm hb (le_of_mul_le_mul_left hbb hq)
  have he₀ : X t - p • A = (1-p) • C := by rw [hx,add_sub_cancel_left]
  let g (s:ℝ) := ‖X s-p • A‖^2-((1-p)*s)^2
  have he : g t=0 := by simp only [g,he₀,norm_smul,Real.norm_eq_abs,abs_of_pos hq,hnorm,sub_self]
  have glo : IsLocalMin g t := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
    have z := boundary_ball (shell_convex K s) (hX s ⟨hs.1.le,hs.2.le⟩) (base_subset K s hA) (disk_subset K s) hp.1 hp.2
    have hs' := hr.trans hs.1
    change g t ≤ g s; rw [he]; exact sub_nonneg.2 (pow_le_pow_left₀ (mul_nonneg hq.le hs'.le) z 2)
  have gd := (hD.sub_const (p • A)).norm_sq.sub (((hasDerivAt_id t).const_mul (1-p)).pow 2)
  have gz : deriv g t=0 := glo.deriv_eq_zero
  rw [show deriv g t=_ from gd.deriv,he₀,real_inner_smul_left] at gz
  have hCv : ⟪C,v⟫_ℝ=(1-p)*t := by
    simp only [id_eq, Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one] at gz
    have hzero : (1-p)*(⟪C,v⟫_ℝ-(1-p)*t)=0 := by linarith only [gz]
    exact sub_eq_zero.1 ((mul_eq_zero.1 hzero).resolve_left hq.ne')
  have norml (y : ℂ) (hy : y∈shell K t) : ⟪y,v⟫_ℝ ≤ ⟪X t,v⟫_ℝ := by
    have h := right_slope ht.2 (hD.sub_const y).norm_sq fun s hts hs => by
      have z := fej t inI s ⟨ht.1.le.trans hts,hs⟩ hts y hy
      simpa only [dist_eq_norm] using pow_le_pow_left₀ dist_nonneg z 2
    simp only [inner_sub_left] at h; linarith
  have na := norml A (base_subset K t hA)
  have nc := norml C (disk_subset K t hC)
  have eqc : ⟪X t,v⟫_ℝ=⟪C,v⟫_ℝ := by
    rw [hx,inner_add_left,real_inner_smul_left,real_inner_smul_left] at na nc ⊢
    have hcA : ⟪A,v⟫_ℝ ≤ ⟪C,v⟫_ℝ := by
      by_contra! hh; nlinarith [mul_pos hq (sub_pos.2 hh)]
    nlinarith [mul_nonneg hp.1 (sub_nonneg.2 hcA)]
  have hv := aligned ht' hq hnorm hCv fun z hz => (norml z (disk_subset K t hz)).trans eqc.le
  have supp (z : ℂ) (hz : z∈shell K t) : ⟪C,z⟫_ℝ ≤ t^2 := by
    have hi := (norml z hz).trans eqc.le
    have hscaled := mul_le_mul_of_nonneg_left hi ht'.le
    rw [←real_inner_smul_right,←real_inner_smul_right,hv,real_inner_smul_right,real_inner_smul_right,real_inner_self_eq_norm_sq,hnorm] at hscaled
    simpa only [real_inner_comm C z] using le_of_mul_le_mul_left hscaled hq
  by_cases hp0 : p=0
  · have heX : X t=C := by simpa [hp0] using hx
    exact ⟨⟨X t,C,0,⟨le_rfl,zero_le_one⟩,bx,by simpa using heX,by simpa [hp0] using hv,
      by simp [heX,hnorm],fun z hz=>by simpa using sub_nonpos.2 (supp z hz)⟩⟩
  have hp' : 0<p := lt_of_le_of_ne hp.1 (Ne.symm hp0)
  have efa : ⟪C,A⟫_ℝ=t^2 := by
    have hcz (z : ℂ) : (1-p)*⟪C,z⟫_ℝ=t*⟪v,z⟫_ℝ := by
      simpa only [real_inner_smul_left] using congrArg (fun w => ⟪w,z⟫_ℝ) hv.symm
    have heA : ⟪A,v⟫_ℝ=⟪C,v⟫_ℝ := by
      rw [hx,inner_add_left,real_inner_smul_left,real_inner_smul_left] at eqc
      have he : p*(⟪A,v⟫_ℝ-⟪C,v⟫_ℝ)=0 := by linarith only [eqc]
      exact sub_eq_zero.1 ((mul_eq_zero.1 he).resolve_left hp0)
    have h₁ := hcz A; have h₂ := hcz C
    rw [real_inner_self_eq_norm_sq,hnorm] at h₂
    rw [real_inner_comm v A,real_inner_comm v C] at heA
    rw [heA] at h₁
    nlinarith
  have bA : A∈frontier (shell K t) := by
    refine ⟨subset_closure (base_subset K t hA),?_⟩
    intro hans
    have hin := (shell_convex K t).openSegment_interior_self_subset_interior hans (disk_subset K t hC)
    exact bx.2 (hin ⟨p,1-p,hp',hq,by ring,hx.symm⟩)
  exact ⟨⟨A,C,p,hp,bA,hx,hv,by rw [efa]; ring,fun z hz=>mul_nonpos_of_nonneg_of_nonpos hq.le (sub_nonpos.2 (supp z hz))⟩⟩
end SymmetricCurve
end

section
namespace SymmetricCurve
open Set Metric
open scoped InnerProductSpace

lemma motion_compare {S : Set ℂ} (hc : Convex ℝ S) (hclosed : IsClosed S) {t : ℝ} (ht : 0 ≤ t)
    (hB : closedBall (0:ℂ) t ⊆ S) {x y v w : ℂ} (P : Motion S t x v) (Q : Motion S t y w) :
    0 ≤ ⟪x-y, (x-y)-t • (v-w)⟫_ℝ := by
  rcases P with ⟨A,C,p,hp,hAf,hpx,hpv,hpt,hps⟩
  rcases Q with ⟨B,D,q,hq,hBf,hqx,hqv,hqt,hqs⟩
  have hA := hclosed.frontier_subset hAf
  have hA' := hclosed.frontier_subset hBf
  have lb (A : ℂ) (h : A ∈ frontier S) : t ≤ ‖A‖ := by
    simpa only [sub_zero,one_mul,zero_smul] using boundary_ball hc h (hclosed.frontier_subset h) hB (p := 0) le_rfl zero_le_one
  have u := lb A hAf
  have u' := lb B hBf
  have lab : ⟪A,B⟫_ℝ-t^2 ≤ Real.sqrt (‖A‖^2-t^2)*Real.sqrt (‖B‖^2-t^2) := by
    rcases le_total ‖B‖ ‖A‖ with h | h
    · exact site_sqrt ht u' h (fun _ hp hq => boundary_ball hc hBf hA hB hp hq)
    · rw [real_inner_comm B A,mul_comm]; exact site_sqrt ht u h (fun _ hp hq => boundary_ball hc hAf hA' hB hp hq)
  have hi := upper_scalar hp.1 hq.1 (show 0≤‖A‖^2-t^2 by nlinarith) (show 0≤‖B‖^2-t^2 by nlinarith) lab hpt hqt (hps B hA') (hqs A hA)
  have he : (x-y)-t • (v-w)=p • A-q • B := by rw [hpx,hqx,smul_sub,hpv,hqv]; abel
  rw [he,hpx,hqx]
  simp only [inner_sub_left,inner_sub_right,inner_add_left,real_inner_smul_left,real_inner_smul_right,real_inner_self_eq_norm_sq]
  rw [real_inner_comm A B]
  simp only [norm_smul,Real.norm_eq_abs,abs_of_nonneg hp.1,abs_of_nonneg hq.1]
  linarith only [hi]
end SymmetricCurve
end

section
open Set Metric MeasureTheory Filter
open scoped RealInnerProductSpace NNReal Interval
namespace SymmetricCurve

/-- Integrating the pointwise lower chord inequality. The paths only need
to be Lipschitz on the closed time interval. -/
theorem integrate_chord {r R : ℝ} (hr : 0 < r) (order : r ≤ R) {X Y : ℝ → ℂ}
    {A B : ℝ≥0} (hx : LipschitzOnWith A X (Icc r R)) (hy : LipschitzOnWith B Y (Icc r R))
    (pointwise : ∀ t ∈ Ioo r R, ∀ v w, HasDerivAt X v t → HasDerivAt Y w t →
      0 ≤ ⟪X t-Y t, (X t-Y t)-t • (v-w)⟫) :
    dist (X R) (Y R) / R ≤ dist (X r) (Y r) / r := by
  let d (t : ℝ) := dist (X t) (Y t)
  let E (t : ℝ) := d t ^ 2 / t ^ 2
  have dl : LipschitzOnWith (A+B) d (uIcc r R) := by
    rw [uIcc_of_le order]
    apply LipschitzOnWith.of_dist_le_mul
    intro s hs t ht
    calc
      dist (d s) (d t) ≤ dist (X s) (X t) + dist (Y s) (Y t) :=
        dist_dist_dist_le _ _ _ _
      _ ≤ (A:ℝ)*dist s t+(B:ℝ)*dist s t :=
        add_le_add (hx.dist_le_mul s hs t ht) (hy.dist_le_mul s hs t ht)
      _ = _ := by push_cast; ring
  have invSmooth : ContDiffOn ℝ 1 (fun t : ℝ => (t^2)⁻¹) (uIcc r R) := by
    apply (contDiffOn_id.pow 2).inv
    intro t ht
    rw [uIcc_of_le order] at ht
    exact pow_ne_zero _ (hr.trans_le ht.1).ne'
  have dac := dl.absolutelyContinuousOnInterval
  have Eac : AbsolutelyContinuousOnInterval E r R := by
    simpa only [E, pow_two, div_eq_mul_inv] using
      (dac.fun_mul dac).fun_mul invSmooth.absolutelyContinuousOnInterval
  have integral : (∫ t in r..R, deriv E t) ≤ 0 := by
    rw [intervalIntegral.integral_of_le order]
    apply integral_nonpos_of_ae
    change ∀ᵐ t ∂volume.restrict (Ioc r R), deriv E t ≤ 0
    rw [ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [hx.ae_differentiableWithinAt_of_mem (μ := volume),
      hy.ae_differentiableWithinAt_of_mem (μ := volume), volume.ae_ne R] with t hxt hyt hne
    intro ht
    have ti : t ∈ Ioo r R := ⟨ht.1, lt_of_le_of_ne ht.2 hne⟩
    have hn := Icc_mem_nhds ti.1 ti.2
    have xDer := ((hxt ⟨ti.1.le, ti.2.le⟩).differentiableAt hn).hasDerivAt
    have yDer := ((hyt ⟨ti.1.le, ti.2.le⟩).differentiableAt hn).hasDerivAt
    have force := pointwise t ti _ _ xDer yDer
    rw [inner_sub_right, real_inner_self_eq_norm_sq, real_inner_smul_right] at force
    have tpos : 0 < t := hr.trans ti.1
    have numerator := (xDer.sub yDer).norm_sq
    have denominator := (hasDerivAt_id t).pow 2
    have slope := (numerator.div denominator (pow_ne_zero _ tpos.ne')).deriv
    change deriv E t ≤ 0
    have eq : deriv E t =
        (2*⟪X t-Y t,deriv X t-deriv Y t⟫ * t^2-‖X t-Y t‖^2*(2*t))/(t^2)^2 := by
      have same : E = ((fun s : ℝ => ‖X s-Y s‖^2) / (id : ℝ → ℝ)^2) := by
        funext s
        simp [E,d,dist_eq_norm]
      rw [same]
      simpa only [Pi.sub_apply, Pi.pow_apply, id_eq, Nat.cast_ofNat, pow_one,
        mul_one, Nat.reduceSub] using slope
    rw [eq]
    apply div_nonpos_of_nonpos_of_nonneg _ (sq_nonneg _)
    nlinarith only [mul_nonneg tpos.le force]
  rw [Eac.integral_deriv_eq_sub] at integral
  apply (sq_le_sq₀ (div_nonneg dist_nonneg (hr.trans_le order).le) (div_nonneg dist_nonneg hr.le)).mp
  simpa only [div_pow, E, d] using (sub_nonpos.mp integral)

end SymmetricCurve
end

section
open Set Metric
namespace CurveEndpoints
open OMA.S_mo_134083

/-- The nearest frontier norm equals the distance to the complement. -/
theorem innerRadius_eq {K : Set ℂ} (hK : IsCompact K) (h0 : (0:ℂ) ∈ K) :
    innerRadius K = infDist 0 Kᶜ := by
  obtain ⟨y, hy, hdist⟩ := hK.exists_mem_frontier_infDist_compl_eq_dist h0
  have hny : ‖y‖ = infDist 0 Kᶜ := by simpa using hdist.symm
  unfold innerRadius
  have hnon : ((fun z : ℂ => ‖z‖) '' frontier K).Nonempty := ⟨‖y‖, y, hy, rfl⟩
  apply le_antisymm
  · rw [← hny]
    exact csInf_le ⟨0, fun a ⟨z, _, hz⟩ => hz ▸ norm_nonneg z⟩ ⟨y, hy, rfl⟩
  · apply le_csInf hnon
    rintro a ⟨z, hz, rfl⟩
    rw [frontier_eq_closure_inter_closure] at hz
    have hz' : z ∈ closure Kᶜ := hz.2
    simpa only [infDist_closure, dist_zero_left] using (infDist_le_dist_of_mem (x := (0:ℂ)) hz')

/-- Symmetry carries every boundary point to its antipode. -/
theorem frontier_antipode {K : Set ℂ} (hs : ∀ z : ℂ, z ∈ K ↔ -z ∈ K)
    {z : ℂ} (hz : z ∈ frontier K) : -z ∈ frontier K := by
  have pre : (fun w : ℂ => -w) ⁻¹' K = K := Set.ext fun w => (hs w).symm
  have hh := (continuous_neg : Continuous (fun w : ℂ => -w)).frontier_preimage_subset K
  rw [pre] at hh
  exact hh hz

/-- The radii from the registered problem bound concentric closed balls. -/
theorem bounding_disks {K : Set ℂ} (h : symmetricBody K) :
    0 < innerRadius K ∧ innerRadius K ≤ diam (frontier K) / 2 ∧
    closedBall (0:ℂ) (innerRadius K) ⊆ K ∧ K ⊆ closedBall (0:ℂ) (diam (frontier K) / 2) := by
  obtain ⟨compact, _, inside, symmK, _⟩ := h
  have h0 : (0:ℂ) ∈ K := interior_subset inside
  have radius := innerRadius_eq compact h0
  have pos : 0 < innerRadius K := by
    rw [radius, ← infDist_pos_iff_notMem_closure (nonempty_compl.mpr compact.ne_univ), closure_compl]
    exact fun hn => hn inside
  have contained : closedBall (0:ℂ) (innerRadius K) ⊆ K := by
    rw [radius]
    simpa only [compact.isClosed.closure_eq] using closedBall_infDist_compl_subset_closure h0
  have bound (z : ℂ) (hz : z ∈ frontier K) : ‖z‖ ≤ diam (frontier K) / 2 := by
    have hh := dist_le_diam_of_mem (compact.isBounded.subset compact.isClosed.frontier_subset) hz (frontier_antipode symmK hz)
    have hd : dist z (-z) = 2 * ‖z‖ := by simp [dist_eq_norm, ← two_mul]
    rw [hd] at hh
    linarith
  have outer : K ⊆ closedBall (0:ℂ) (diam (frontier K) / 2) := by
    intro z hz
    rw [mem_closedBall, dist_zero_right]
    exact Complex.norm_le_of_forall_mem_frontier_norm_le (f := id)
      compact.isBounded differentiable_id.diffContOnCl bound (subset_closure hz)
  obtain ⟨y, hy, hd⟩ := compact.exists_mem_frontier_infDist_compl_eq_dist h0
  exact ⟨pos, by simpa [radius, hd] using bound y hy, contained, outer⟩

end CurveEndpoints
end

section
open Set Metric OMA.S_mo_134083
namespace CurveEndpoints

/-- A surjective map with both chord bounds gives the required boundary homeomorphism. -/
theorem homeo_of_chord_bounds {K : Set ℂ} {r R : ℝ}
    (hr : 0 < r) (hR : 0 ≤ R) (F : UnitCircle → ℂ) (onto : range F = frontier K)
    (upperBound : ∀ x y, dist (F x) (F y) ≤ R * dist x y)
    (lowerBound : ∀ x y, r * dist x y ≤ dist (F x) (F y)) :
    ∃ f : UnitCircle ≃ₜ ↥(frontier K),
      (∀ x y, dist (f x) (f y) ≤ R * dist x y) ∧
      ∀ x y, r * dist x y ≤ dist (f x) (f y) := by
  classical
  let G : UnitCircle → ↥(frontier K) := fun x =>
    ⟨F x, onto ▸ mem_range_self x⟩
  have bij : Function.Bijective G := by
    constructor
    · intro x y eqs
      have eqF : F x = F y := congrArg Subtype.val eqs
      have le := lowerBound x y
      rw [eqF, dist_self] at le
      by_contra hxy
      exact (not_lt_of_ge le) (mul_pos hr (dist_pos.mpr hxy))
    · rintro ⟨y, hy⟩
      rw [← onto] at hy
      obtain ⟨x, rfl⟩ := hy
      exact ⟨x, rfl⟩
  have lip : LipschitzWith ⟨R, hR⟩ G := LipschitzWith.of_dist_le_mul upperBound
  let e := Equiv.ofBijective G bij
  have he : Continuous e := lip.continuous
  exact ⟨he.homeoOfEquivCompactToT2, upperBound, lowerBound⟩

end CurveEndpoints
end

section
namespace SymmetricCurve
open Set Metric
open scoped InnerProductSpace NNReal

/-- A compact convex body between two concentric Euclidean disks has a boundary parametrization with their two radii as chord constants. -/
theorem sharp_of_disks {K : Set ℂ} {r R : ℝ} (hk : IsCompact K) (hc : Convex ℝ K)
    (hr : 0 < r) (hrR : r ≤ R) (hlo : closedBall 0 r ⊆ K) (hhi : K ⊆ closedBall 0 R) :
    ∃ f : ↥(sphere (0 : ℂ) 1) ≃ₜ ↥(frontier K),
      (∀ x y, dist (f x) (f y) ≤ R * dist x y) ∧ ∀ x y, r * dist x y ≤ dist (f x) (f y) := by
  classical
  let : Fact (r ≤ R) := ⟨hrR⟩
  have hR := hr.trans_le hrR
  have hne : K.Nonempty := ⟨0,hlo (mem_closedBall_self hr.le)⟩
  let C (t : Icc r R) := shell K t
  let B (t : Icc r R) := frontier (C t)
  have closed (t : Icc r R) : IsClosed (C t) := (shell_compact hk hc hne (hr.le.trans t.property.1)).isClosed
  have comp (t : Icc r R) : IsCompact (B t) := (shell_compact hk hc hne (hr.le.trans t.property.1)).of_isClosed_subset isClosed_frontier ((closed t).frontier_subset)
  have hbody₁ : shell K r = K := by rw [shell,union_eq_left.2 hlo,hc.convexHull_eq]
  have hbody₂ : shell K R = closedBall 0 R := by rw [shell,union_eq_right.2 hhi,(convex_closedBall (0:ℂ) R).convexHull_eq]
  have leftB : B ⊤=sphere (0:ℂ) R := by change frontier (shell K R)=_; rw [hbody₂,frontier_closedBall _ hR.ne']
  have rightB : B ⊥=frontier K := by change frontier (shell K r)=_; rw [hbody₁]
  obtain ⟨F,mem,first,last,spatial,travel,fejer⟩ := continuous_transport (C:=C) (B:=B) (c:=fun z : Icc r R => (z:ℝ))
      (fun _ _ h => shell_mono K h) comp (shell_step hk hc hne hr)
  let L := B ⊤ ⊕ B ⊥
  let X (i:L) (t:ℝ) : ℂ := if h : t∈Icc r R then F ⟨t,h⟩ i else 0
  have ex (i:L) (t:ℝ) (h:t∈Icc r R) : X i t=F ⟨t,h⟩ i := dif_pos h
  have timeLip (i:L) : LipschitzOnWith 1 (X i) (Icc r R) := by
    apply LipschitzOnWith.of_dist_le_mul; intro s hs t ht
    rw [ex _ _ hs,ex _ _ ht,NNReal.coe_one,one_mul,Real.dist_eq]
    rcases le_total s t with le | le
    · rw [abs_of_nonpos (sub_nonpos.2 le),neg_sub]; exact travel ⟨s,hs⟩ ⟨t,ht⟩ le i
    · rw [abs_of_nonneg (sub_nonneg.2 le),dist_comm]; exact travel ⟨t,ht⟩ ⟨s,hs⟩ le i
  have vel (t:ℝ) (ht:t∈Ioo r R) (i:L) (v:ℂ) (der:HasDerivAt (X i) v t) : Nonempty (Motion (shell K t) t (X i t) v) := by
    apply identify_motion hc hne hr ht _ der _ (closed ⟨t,ht.1.le,ht.2.le⟩)
    · intro s hs; rw [ex _ _ hs]; exact mem ⟨s,hs⟩ i
    · intro s hs u hu le y hy; rw [ex _ _ hs,ex _ _ hu]; exact fejer ⟨s,hs⟩ ⟨u,hu⟩ le i y hy
  have evol (i j : L) : dist (F ⊤ i) (F ⊤ j)/R ≤ dist (F ⊥ i) (F ⊥ j)/r := by
    have z := integrate_chord hr hrR (timeLip i) (timeLip j) fun t ht v w hv hw =>
      motion_compare (shell_convex K t) (closed ⟨t,ht.1.le,ht.2.le⟩) (hr.le.trans ht.1.le) (disk_subset K t) (vel t ht i v hv).some (vel t ht j w hw).some
    have bot : (⟨r,le_rfl,hrR⟩ : Icc r R) = ⊥ := Subtype.ext rfl
    have top : (⟨R,hrR,le_rfl⟩ : Icc r R) = ⊤ := Subtype.ext rfl
    simpa only [ex _ r ⟨le_rfl,hrR⟩,ex _ R ⟨hrR,le_rfl⟩,bot,top] using z
  let S := ↥(sphere (0:ℂ) 1)
  let start (x:S) : B ⊤ := ⟨R • x.val, by rw [leftB,mem_sphere,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos hR,
    show ‖x.val‖=1 by simpa only [mem_sphere,dist_zero_right] using x.prop,mul_one]⟩
  have sdist (x y:S) : dist (start x).val (start y).val=R*dist x y := by
    change dist (R • x.val) (R • y.val)=R*dist x y
    rw [dist_eq_norm,← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos hR,Subtype.dist_eq,dist_eq_norm]
  let G (x:S) := F ⊥ (.inl (start x))
  have onto : range G=frontier K := by
    ext y; constructor
    · rintro ⟨x,rfl⟩; rw [←rightB]; exact mem ⊥ _
    · intro hy; let b : B ⊥ := ⟨y,rightB ▸ hy⟩
      let a := F ⊤ (.inr b)
      have rad : ∀ z ∈ B ⊤, ‖z‖=R := by intro z hz; rwa [leftB,mem_sphere,dist_zero_right] at hz
      have ha : ‖a‖=R := rad a (mem ⊤ (.inr b))
      let u : S := ⟨R⁻¹ • a, by rw [mem_sphere,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.2 hR),ha,inv_mul_cancel₀ hR.ne']⟩
      have au : (start u).val=a := by change R • R⁻¹ • a=a; rw [smul_smul,mul_inv_cancel₀ hR.ne',one_smul]
      have he := spatial ⊥ (.inl (start u)) (.inr b)
      rw [first,au,last] at he
      refine ⟨u,dist_eq_zero.1 (le_antisymm ?_ dist_nonneg)⟩
      simpa only [G,a,b,dist_self] using he
  refine CurveEndpoints.homeo_of_chord_bounds hr hR.le G onto ?_ ?_
  · intro x y; simpa only [G,first,sdist] using spatial ⊥ (.inl (start x)) (.inl (start y))
  · intro x y; have he := evol (.inl (start x)) (.inl (start y))
    rw [first,first,sdist,mul_div_cancel_left₀ _ hR.ne',le_div_iff₀ hr,mul_comm] at he
    exact he
end SymmetricCurve
end

section
open Set Metric OMA.S_mo_134083
namespace CurveEndpoints

/-- Specialize the concentric-disk transport to the exact registered conclusion. -/
theorem conclude
    (transport : ∀ {K : Set ℂ} {r R : ℝ}, IsCompact K → Convex ℝ K →
      0 < r → r ≤ R → closedBall 0 r ⊆ K → K ⊆ closedBall 0 R →
      ∃ f : UnitCircle ≃ₜ ↥(frontier K),
        (∀ x y, dist (f x) (f y) ≤ R * dist x y) ∧
        ∀ x y, r * dist x y ≤ dist (f x) (f y)) :
    ∀ K : Set ℂ, symmetricBody K →
      (∃ f : UnitCircle ≃ₜ ↥(frontier K), upper f ∧
        ∀ x y, innerRadius K * dist x y ≤ dist (f x) (f y)) ∧
      (∃ f : UnitCircle ≃ₜ ↥(frontier K), upper f) := by
  intro K h
  obtain ⟨pos, order, innerBall, outerBall⟩ := bounding_disks h
  obtain ⟨f, upperF, lowerF⟩ := transport h.1 h.2.1 pos order innerBall outerBall
  exact ⟨⟨f, upperF, lowerF⟩, f, upperF⟩

end CurveEndpoints
end

theorem OMA.solution : type_of% @OMA.S_mo_134083.main :=
  CurveEndpoints.conclude (@SymmetricCurve.sharp_of_disks)
