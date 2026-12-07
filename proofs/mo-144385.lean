import OMAStatements.S_mo_144385
import Mathlib.CategoryTheory.ConcreteCategory.EpiMono

open CategoryTheory CategoryTheory.Limits Order Set TopologicalSpace

namespace R144385

abbrev alex {E} (r : E → E → Prop) : TopologicalSpace E where
  IsOpen U := ∀ x y, r x y → x ∈ U → y ∈ U
  isOpen_univ := by simp
  isOpen_inter _ _ hU hV x y h xy := ⟨hU x y h xy.1, hV x y h xy.2⟩
  isOpen_sUnion _ hS x y h hx := let ⟨U, hU, hxU⟩ := mem_sUnion.1 hx; mem_sUnion.2 ⟨U, hU, hS U hU x y h hxU⟩

abbrev O {E} (r : E → E → Prop) := @Opens E (alex r)
lemma oExt {E} {r : E → E → Prop} {U V : O r} (h : (U : Set E) = V) : U = V := @Opens.ext E (alex r) U V h
def mkO {E} {r : E → E → Prop} (U : Set E) (h : ∀ x y, r x y → x ∈ U → y ∈ U) : O r := @Opens.mk E (alex r) U h
@[simp] lemma mem_mkO {E} {r : E → E → Prop} (U : Set E) h x : x ∈ (mkO (r := r) U h : O r) ↔ x ∈ U := Iff.rfl

abbrev rX (x y : Fin 2) := x = 0 ∧ y = 1
abbrev rX' (_ _ : Fin 2) := False
abbrev rB (x y : Fin 3) := x < y
abbrev rA (x y : Fin 3) := x ≠ 2 ∧ y = 2
abbrev rC (x y : Fin 3) := x = 1 ∧ y = 2
def p (x : Fin 3) : Fin 2 := if x = 0 then 0 else 1

def preW {E F} {r : E → E → Prop} {s : F → F → Prop} (m : E → F) (hm : ∀ x y, r x y → s (m x) (m y) ∨ m x = m y) :
    Frm.of (O s) ⟶ Frm.of (O r) := by
  letI : TopologicalSpace E := alex r; letI : TopologicalSpace F := alex s
  exact Frm.ofHom (Opens.comap ⟨m, continuous_def.2 fun U hU x y hxy hx => (hm x y hxy).elim (hU _ _ · hx) (fun e => show m y ∈ U from e ▸ hx)⟩)

noncomputable def gF : Frm.of (O rX) ⟶ Frm.of (O rX') := preW id fun _ _ h => h.elim
noncomputable def bF : Frm.of (O rX) ⟶ Frm.of (O rB) := preW p fun x y h => by fin_cases x <;> fin_cases y <;> simp_all [rB, p, rX]
noncomputable def aF : Frm.of (O rX) ⟶ Frm.of (O rA) := preW p fun x y h => by fin_cases x <;> fin_cases y <;> simp_all [rA, p, rX]
noncomputable def fF : Frm.of (O rB) ⟶ Frm.of (O rA) := preW id fun x y h => .inl (by dsimp; rw [h.2]; exact lt_of_le_of_ne (by omega) h.1)
noncomputable def iF : Frm.of (O rA) ⟶ Frm.of (O rC) := preW id fun _ _ h => .inl ⟨by rw [h.1]; decide, h.2⟩
noncomputable def jF : Frm.of (O rX') ⟶ Frm.of (O rC) := preW p fun _ _ h => .inr (by rw [h.1, h.2]; decide)

def qX : O rX := mkO {1} fun _ _ h _ => by simp [h.2]
def rX'0 : O rX' := mkO {0} fun _ _ h _ => h.elim
def qX'1 : O rX' := mkO {1} fun _ _ h _ => h.elim
def wB : O rB := mkO {2} fun x y h hx => by rw [mem_singleton_iff] at hx; subst x; have := y.isLt; have : (2 : Fin 3) < y := h; omega
def wC : O rC := mkO {2} fun _ _ h _ => by simp [h.2]
def qC : O rC := mkO {1, 2} fun _ _ h _ => by simp [h.2]
def rC0 : O rC := mkO {0} fun _ _ h hx => by simp [h.1] at hx
def hA : O rA := mkO {0, 2} fun _ _ h _ => by simp [h.2]
def qB : O rB := mkO {1, 2} fun x y h hx => by fin_cases x <;> fin_cases y <;> simp_all [rB]
def qA : O rA := mkO {1, 2} fun _ _ h _ => by simp [h.2]
def wA : O rA := mkO {2} fun _ _ h _ => by simp [h.2]

lemma ext2 {r : Fin 2 → Fin 2 → Prop} {U V : O r} (h0 : (0 : Fin 2) ∈ (U : Set _) ↔ (0 : Fin 2) ∈ (V : Set _))
    (h1 : (1 : Fin 2) ∈ (U : Set _) ↔ (1 : Fin 2) ∈ (V : Set _)) : U = V := oExt <| Set.ext fun x => by fin_cases x <;> assumption
lemma ext3 {r : Fin 3 → Fin 3 → Prop} {U V : O r} (h0 : (0 : Fin 3) ∈ (U : Set _) ↔ (0 : Fin 3) ∈ (V : Set _))
    (h1 : (1 : Fin 3) ∈ (U : Set _) ↔ (1 : Fin 3) ∈ (V : Set _)) (h2 : (2 : Fin 3) ∈ (U : Set _) ↔ (2 : Fin 3) ∈ (V : Set _)) : U = V :=
  oExt <| Set.ext fun x => by fin_cases x <;> assumption

noncomputable def rPart {T} [Frame T] (R : T) (U : O rC) : T := by classical exact if (0 : Fin 3) ∈ (U : Set _) then R else ⊥
noncomputable def qPart {T} [Frame T] (Q W : T) (U : O rC) : T := by classical exact if (1 : Fin 3) ∈ (U : Set _) then Q else if (2 : Fin 3) ∈ (U : Set _) then W else ⊥

set_option maxHeartbeats 1800000 in
noncomputable def pushFrame {T} [Frame T] (R Q W : T) (hW : W ≤ Q) (hRQ : IsCompl R Q) : FrameHom (O rC) T := by
  classical
  let : Finite (O rC) := Finite.of_injective (fun U : O rC => (U : Set (Fin 3))) fun _ _ => oExt
  let F0 := rPart R; let F1 := qPart Q W
  have h01 U V : F0 U ⊓ F1 V = ⊥ := le_antisymm (hRQ.inf_eq_bot ▸ inf_le_inf (by change (if _ then R else ⊥) ≤ R; split <;> simp)
    (by change (if _ then Q else if _ then W else ⊥) ≤ Q; split; exact le_rfl; split; exact hW; exact bot_le)) bot_le
  have hi0 U V : F0 (U ⊓ V) = F0 U ⊓ F0 V := by by_cases hU : (0 : Fin 3) ∈ (U : Set _) <;> by_cases hV : (0 : Fin 3) ∈ (V : Set _) <;> simp [F0, rPart, hU, hV]
  have hs0 U V : F0 (U ⊔ V) = F0 U ⊔ F0 V := by by_cases hU : (0 : Fin 3) ∈ (U : Set _) <;> by_cases hV : (0 : Fin 3) ∈ (V : Set _) <;> simp [F0, rPart, hU, hV]
  have hi1 U V : F1 (U ⊓ V) = F1 U ⊓ F1 V := by
    have hu := @Opens.isOpen _ (alex rC) U 1 2 ⟨rfl, rfl⟩; have hv := @Opens.isOpen _ (alex rC) V 1 2 ⟨rfl, rfl⟩
    by_cases hU1 : (1 : Fin 3) ∈ (U : Set _) <;> by_cases hV1 : (1 : Fin 3) ∈ (V : Set _) <;>
      by_cases hU2 : (2 : Fin 3) ∈ (U : Set _) <;> by_cases hV2 : (2 : Fin 3) ∈ (V : Set _) <;> simp_all [F1, qPart]
  have hs1 U V : F1 (U ⊔ V) = F1 U ⊔ F1 V := by
    by_cases hU1 : (1 : Fin 3) ∈ (U : Set _) <;> by_cases hV1 : (1 : Fin 3) ∈ (V : Set _) <;>
      by_cases hU2 : (2 : Fin 3) ∈ (U : Set _) <;> by_cases hV2 : (2 : Fin 3) ∈ (V : Set _) <;>
      simp [F1, qPart, hU1, hV1, hU2, hV2, sup_eq_left.2 hW, sup_eq_right.2 hW]
  refine ⟨⟨⟨fun U => F0 U ⊔ F1 U, fun U V => by rw [hi0, hi1, inf_sup_left, inf_sup_right, inf_sup_right, h01, inf_comm (F1 U) (F0 V), h01]; simp⟩,
    by simpa [F0, F1, rPart, qPart] using hRQ.sup_eq_top⟩, fun S => ?_⟩
  change F0 (sSup S) ⊔ F1 (sSup S) = sSup ((fun U => F0 U ⊔ F1 U) '' S)
  induction S, S.toFinite using Set.Finite.induction_on with
  | empty => simp [F0, F1, rPart, qPart]
  | @insert x S _ _ ih => rw [sSup_insert, image_insert_eq, sSup_insert, hs0, hs1, ← ih]; ac_rfl

lemma p1 : p ⁻¹' ({1} : Set (Fin 2)) = {1, 2} := Set.ext fun x => by fin_cases x <;> simp [p]
lemma j_q : jF qX'1 = qC := oExt p1
lemma j_r : jF rX'0 = rC0 := oExt (show p ⁻¹' ({0} : Set (Fin 2)) = {0} from Set.ext fun x => by fin_cases x <;> simp [p])
lemma b_q : bF qX = qB := oExt p1
lemma a_q : aF qX = qA := oExt p1
lemma map_c {T : Frm} (m : Frm.of (O rX') ⟶ T) : IsCompl (m rX'0) (m qX'1) :=
  (⟨disjoint_iff_inf_le.2 (by apply ext2 <;> simp [rX'0, qX'1] : rX'0 ⊓ qX'1 = ⊥).le,
    codisjoint_iff_le_sup.2 (by apply ext2 <;> simp [rX'0, qX'1] : rX'0 ⊔ qX'1 = ⊤).ge⟩ : IsCompl rX'0 qX'1).map m.hom

lemma same_q {Z : Frm} {z : Frm.of (O rX) ⟶ Z} (s : PushoutCocone z gF) : s.inl (z qX) = s.inr qX'1 := by
  rw [show qX'1 = gF qX from (oExt rfl).symm]; exact congrArg (fun m : Frm.of (O rX) ⟶ s.pt => m qX) s.condition

noncomputable def cMed {Z : Frm} {z : Frm.of (O rX) ⟶ Z} (w : Z) (hw : w ≤ z qX) (s : PushoutCocone z gF) : Frm.of (O rC) ⟶ s.pt :=
  Frm.ofHom (pushFrame (s.inr rX'0) (s.inr qX'1) (s.inl w) ((OrderHomClass.monotone s.inl.hom hw).trans_eq (same_q s)) (map_c s.inr))

lemma med_w {Z : Frm} {z : Frm.of (O rX) ⟶ Z} (w : Z) (hw : w ≤ z qX) (s : PushoutCocone z gF) : cMed w hw s wC = s.inl w := by
  classical change rPart _ wC ⊔ qPart _ _ wC = _; simp [rPart, qPart, wC]
lemma med_q {Z : Frm} {z : Frm.of (O rX) ⟶ Z} (w : Z) (hw : w ≤ z qX) (s : PushoutCocone z gF) : cMed w hw s qC = s.inr qX'1 := by
  classical change rPart _ qC ⊔ qPart _ _ qC = _; simp [rPart, qPart, qC]
lemma med_r {Z : Frm} {z : Frm.of (O rX) ⟶ Z} (w : Z) (hw : w ≤ z qX) (s : PushoutCocone z gF) : cMed w hw s rC0 = s.inr rX'0 := by
  classical change rPart _ rC0 ⊔ qPart _ _ rC0 = _; simp [rPart, qPart, rC0]

lemma po_left {Z : Frm} {z : Frm.of (O rX) ⟶ Z} {i : Z ⟶ Frm.of (O rC)} (w : Z) (hw : w ≤ z qX) (hi : i w = wC)
    (comm : z ≫ i = gF ≫ jF) (left : ∀ s : PushoutCocone z gF, i ≫ cMed w hw s = s.inl) : IsPushout z gF i jF := by
  refine IsPushout.of_isColimit' (CommSq.mk comm) (PushoutCocone.IsColimit.mk comm (cMed w hw) left (fun s => Frm.ext fun U => ?_) fun s m hl hr => Frm.ext fun U => ?_)
  · classical by_cases h0 : (0 : Fin 2) ∈ U <;> by_cases h1 : (1 : Fin 2) ∈ U
    · rw [show U = ⊤ by apply ext2 <;> simp [h0, h1]]; simp only [map_top]
    · rw [show U = rX'0 by apply ext2 <;> simp [h0, h1, rX'0], Frm.comp_apply, j_r, med_r]
    · rw [show U = qX'1 by apply ext2 <;> simp [h0, h1, qX'1], Frm.comp_apply, j_q, med_q]
    · rw [show U = ⊥ by apply ext2 <;> simp [h0, h1]]; simp only [map_bot]
  · have hw' : m wC = cMed w hw s wC := by rw [med_w, ← hi]; exact congrArg (fun k : Z ⟶ s.pt => k w) hl
    have hq' : m qC = cMed w hw s qC := by rw [med_q, ← j_q]; exact congrArg (fun k : Frm.of (O rX') ⟶ s.pt => k qX'1) hr
    have hr' : m rC0 = cMed w hw s rC0 := by rw [med_r, ← j_r]; exact congrArg (fun k : Frm.of (O rX') ⟶ s.pt => k rX'0) hr
    classical by_cases h0 : (0 : Fin 3) ∈ U <;> by_cases h1 : (1 : Fin 3) ∈ U
    · have h2 := @Opens.isOpen _ (alex rC) U 1 2 ⟨rfl, rfl⟩ h1
      rw [show U = ⊤ by apply ext3 <;> simp [h0, h1, h2]]; simp only [map_top]
    · by_cases h2 : (2 : Fin 3) ∈ U
      · rw [show U = rC0 ⊔ wC by apply ext3 <;> simp [h0, h1, h2, rC0, wC]]; simp only [map_sup, hw', hr']
      · rw [show U = rC0 by apply ext3 <;> simp [h0, h1, h2, rC0], hr']
    · have h2 := @Opens.isOpen _ (alex rC) U 1 2 ⟨rfl, rfl⟩ h1
      rw [show U = qC by apply ext3 <;> simp [h0, h1, h2, qC], hq']
    · by_cases h2 : (2 : Fin 3) ∈ U
      · rw [show U = wC by apply ext3 <;> simp [h0, h1, h2, wC], hw']
      · rw [show U = ⊥ by apply ext3 <;> simp [h0, h1, h2]]; simp only [map_bot]

lemma open_fib {r : Fin 3 → Fin 3 → Prop} (π : Frm.of (O rX) ⟶ Frm.of (O r))
    (hπ : ∀ U : O rX, @Opens.carrier _ (alex r) (π U) = p ⁻¹' (@Opens.carrier _ (alex rX) U))
    (h2 : ∀ U : O r, (U : Set (Fin 3)).Nonempty → (2 : Fin 3) ∈ (U : Set _)) :
    ∃ d : O r → O rX, GaloisConnection d π ∧ ∀ v w, d (v ⊓ π w) = d v ⊓ w :=
  ⟨fun v => mkO (p '' (v : Set _)) fun _ _ h ⟨z, hz, _⟩ => ⟨2, h2 v ⟨z, hz⟩, by simp [p, h.2]⟩,
   fun v w => by change p '' (v : Set _) ⊆ w ↔ (v : Set _) ⊆ @Opens.carrier _ (alex r) (π w); rw [hπ, image_subset_iff]; rfl,
   fun v w => oExt (by change p '' ((v : Set _) ∩ @Opens.carrier _ (alex r) (π w)) = p '' (v : Set _) ∩ w; rw [hπ, image_inter_preimage]; rfl)⟩

end R144385

open R144385 in
theorem OMA.solution : type_of% @OMA.S_mo_144385.main := by
  have supA : aF qX ⊔ hA = ⊤ := by rw [a_q]; apply ext3 <;> simp [qA, hA]
  have infA : aF qX ⊓ hA = fF wB := by rw [a_q, show fF wB = wA from oExt rfl]; apply ext3 <;> simp [qA, hA, wA]
  refine ⟨Frm.of (O rX), Frm.of (O rX'), Frm.of (O rB), Frm.of (O rA), Frm.of (O rC), gF, bF, aF, fF, iF, jF,
    fun _ _ h => oExt (congrArg (fun x : O rX' => (x : Set (Fin 2))) h),
    open_fib bF (fun _ => rfl) fun U ⟨x, hx⟩ => if he : x = 2 then he ▸ hx else @Opens.isOpen _ (alex rB) U x 2 (lt_of_le_of_ne (by omega) he) hx,
    open_fib aF (fun _ => rfl) fun U ⟨x, hx⟩ => if he : x = 2 then he ▸ hx else @Opens.isOpen _ (alex rA) U x 2 ⟨he, rfl⟩ hx,
    Frm.ext fun _ => oExt rfl, ?_, ?_, fun h => ?_⟩
  · refine po_left (fF wB) (infA ▸ inf_le_left) (oExt rfl) (Frm.ext fun _ => oExt rfl) fun s => Frm.ext fun U => ?_
    classical by_cases h0 : (0 : Fin 3) ∈ U <;> by_cases h1 : (1 : Fin 3) ∈ U
    · have h2 := @Opens.isOpen _ (alex rA) U 0 2 ⟨by decide, rfl⟩ h0
      rw [show U = ⊤ by apply ext3 <;> simp [h0, h1, h2]]; simp only [map_top]
    · have h2 := @Opens.isOpen _ (alex rA) U 0 2 ⟨by decide, rfl⟩ h0
      rw [show U = hA by apply ext3 <;> simp [h0, h1, h2, hA], Frm.comp_apply,
        show iF hA = rC0 ⊔ wC from oExt (Set.ext fun x => by change x ∈ ({0, 2} : Set (Fin 3)) ↔ x ∈ ({0} : Set (Fin 3)) ∪ {2}; simp [or_comm]),
        map_sup, med_r, med_w]
      have hQ : s.inr qX'1 ⊔ s.inl hA = ⊤ := by rw [← same_q s, ← map_sup, supA, map_top]
      have hI : s.inr qX'1 ⊓ s.inl hA = s.inl (fF wB) := by rw [← same_q s, ← map_inf, infA]
      have hc := map_c s.inr; have hR := congrArg (s.inr rX'0 ⊓ ·) hQ
      rw [inf_sup_left, hc.inf_eq_bot, bot_sup_eq, inf_top_eq] at hR
      calc s.inr rX'0 ⊔ s.inl (fF wB) = (s.inr rX'0 ⊔ s.inr qX'1) ⊓ s.inl hA := by rw [inf_sup_right, hR, hI]
        _ = s.inl hA := by rw [hc.sup_eq_top, top_inf_eq]
    · have h2 := @Opens.isOpen _ (alex rA) U 1 2 ⟨by decide, rfl⟩ h1
      rw [show U = aF qX by rw [a_q]; apply ext3 <;> simp [h0, h1, h2, qA], Frm.comp_apply, show iF (aF qX) = qC by rw [a_q]; exact oExt rfl, med_q, same_q s]
    · by_cases h2 : (2 : Fin 3) ∈ U
      · rw [show U = fF wB by rw [show fF wB = wA from oExt rfl]; apply ext3 <;> simp [h0, h1, h2, wA], Frm.comp_apply, show iF (fF wB) = wC from oExt rfl, med_w]
      · rw [show U = ⊥ by apply ext3 <;> simp [h0, h1, h2]]; simp only [map_bot]
  · refine po_left wB (by rw [b_q]; change ({2} : Set (Fin 3)) ⊆ {1, 2}; simp) (oExt rfl) (Frm.ext fun _ => oExt rfl) fun s => Frm.ext fun U => ?_
    classical by_cases h0 : (0 : Fin 3) ∈ U
    · have h1 := @Opens.isOpen _ (alex rB) U 0 1 (by decide) h0; have h2 := @Opens.isOpen _ (alex rB) U 0 2 (by decide) h0
      rw [show U = ⊤ by apply ext3 <;> simp [h0, h1, h2]]; simp only [map_top]
    · by_cases h1 : (1 : Fin 3) ∈ U
      · have h2 := @Opens.isOpen _ (alex rB) U 1 2 (by decide) h1
        rw [show U = bF qX by rw [b_q]; apply ext3 <;> simp [h0, h1, h2, qB], Frm.comp_apply, show (fF ≫ iF) (bF qX) = qC by rw [b_q]; exact oExt rfl, med_q, same_q s]
      · by_cases h2 : (2 : Fin 3) ∈ U
        · rw [show U = wB by apply ext3 <;> simp [h0, h1, h2, wB], Frm.comp_apply, show (fF ≫ iF) wB = wC from oExt rfl, med_w]
        · rw [show U = ⊥ by apply ext3 <;> simp [h0, h1, h2]]; simp only [map_bot]
  · obtain ⟨U, hU⟩ := (ConcreteCategory.bijective_of_isIso fF).2 hA
    have he : (U : Set (Fin 3)) = {0, 2} := congrArg (fun V : O rA => (V : Set (Fin 3))) hU
    have h1 := @Opens.isOpen _ (alex rB) U 0 1 (by decide) (by rw [he]; simp)
    rw [he] at h1; simp at h1
