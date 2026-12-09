import OMAStatements.S_mo_514413
import Mathlib

open OMA.S_mo_514413

namespace OMA.P_mo_514413

instance : Trans ArtinEq ArtinEq ArtinEq := ⟨ArtinEq.trans⟩

@[simp] lemma litinv (l : Lit) : l.inv.inv = l := by cases l <;> rfl
@[simp] lemma inv_app (u v : List Lit) : invW (u ++ v) = invW v ++ invW u := by
  simp [invW]
@[simp] lemma inv_inv (w : List Lit) : invW (invW w) = w := by
  simp [invW, List.map_map, Function.comp_def]
lemma cancel_lit (l : Lit) : ArtinEq [l,l.inv] [] := by
  cases l
  · exact ArtinEq.cancel_pn _
  · exact ArtinEq.cancel_np _
lemma cancel (w : List Lit) : ArtinEq (w ++ invW w) [] := by
  induction w with
  | nil => exact ArtinEq.refl _
  | cons l t ih =>
    have h := ArtinEq.congr_append (ArtinEq.refl [l])
      (ArtinEq.congr_append ih (ArtinEq.refl [l.inv]))
    have h' : ArtinEq (l :: t ++ invW t ++ [l.inv]) [l,l.inv] := by
      simpa [List.append_assoc] using h
    exact ArtinEq.trans (by simpa [invW, List.append_assoc] using h') (cancel_lit l)
lemma cancel' (w : List Lit) : ArtinEq (invW w ++ w) [] := by
  simpa using cancel (invW w)
lemma inv_eq {u v : List Lit} (h : ArtinEq u v) : ArtinEq (invW u) (invW v) := by
  calc
    ArtinEq (invW u) (invW u ++ (v ++ invW v)) := by
      simpa using ArtinEq.congr_append (ArtinEq.refl (invW u)) (ArtinEq.symm (cancel v))
    ArtinEq _ (invW u ++ (u ++ invW v)) :=
      ArtinEq.congr_append (ArtinEq.refl _) (ArtinEq.congr_append h.symm (ArtinEq.refl _))
    ArtinEq _ (invW v) := by
      simpa [List.append_assoc] using ArtinEq.congr_append (cancel' u) (ArtinEq.refl (invW v))

@[simp] lemma phi_cons (l : Lit) (w : List Lit) : phiW (l::w) = phiLit l :: phiW w := rfl
@[simp] lemma phi_app (u v : List Lit) : phiW (u ++ v) = phiW u ++ phiW v := by simp [phiW]
@[simp] lemma phi_inv (w : List Lit) : phiW (invW w) = invW (phiW w) := by
  simp [phiW, invW, List.map_map, Function.comp_def]
  congr 1
  intro l hl
  cases l <;> rfl
@[simp] lemma phi3 (w : List Lit) : phiW (phiW (phiW w)) = w := by
  induction w with
  | nil => rfl
  | cons l t ih => cases l <;> rename_i g <;> cases g <;> simpa [phiW, phiLit, phiGen] using ih
lemma phi_eq {u v : List Lit} (h : ArtinEq u v) : ArtinEq (phiW u) (phiW v) := by
  induction h with
  | refl => exact .refl _
  | symm _ ih => exact ih.symm
  | trans _ _ ih ih' => exact ih.trans ih'
  | congr_append _ _ ih ih' => simpa using ArtinEq.congr_append ih ih'
  | cancel_pn g => exact .cancel_pn _
  | cancel_np g => exact .cancel_np _
  | braid h => exact .braid (by rename_i x y; cases x <;> cases y <;> simp_all [phiGen])

@[simp] lemma exp_app (u v : List Lit) : expSum (u ++ v) = expSum u + expSum v := by
  induction u with
  | nil => simp [expSum]
  | cons l t ih => cases l <;> simp [expSum, ih, add_assoc]
@[simp] lemma exp_inv (w : List Lit) : expSum (invW w) = -expSum w := by
  induction w with
  | nil => rfl
  | cons l t ih =>
    have e : invW (l::t) = invW t ++ [l.inv] := by simp [invW]
    rw [e, exp_app, ih]
    cases l <;> simp [expSum, Lit.inv] <;> omega
@[simp] lemma exp_phi (w : List Lit) : expSum (phiW w) = expSum w := by
  induction w with
  | nil => rfl
  | cons l t ih => cases l <;> simp [phiLit, expSum, ih]
lemma exp_eq {u v : List Lit} (h : ArtinEq u v) : expSum u = expSum v := by
  induction h with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih ih' => exact ih.trans ih'
  | congr_append _ _ ih ih' => simp [ih,ih']
  | cancel_pn => rfl
  | cancel_np => rfl
  | braid => rfl

lemma mul_assoc3 (x y z : S3) : S3.mul (S3.mul x y) z = S3.mul x (S3.mul y z) := by
  cases x <;> cases y <;> cases z <;> decide
@[simp] lemma mul_e (x : S3) : S3.mul x .e = x := by cases x <;> rfl
@[simp] lemma e_mul (x : S3) : S3.mul .e x = x := by rfl
@[simp] lemma s_app (u v : List Lit) : toS3 (u ++ v) = S3.mul (toS3 u) (toS3 v) := by
  induction u with
  | nil => rfl
  | cons l t ih => cases l <;> simp [toS3, ih, mul_assoc3]
lemma s_eq {u v : List Lit} (h : ArtinEq u v) : toS3 u = toS3 v := by
  induction h with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih ih' => exact ih.trans ih'
  | congr_append _ _ ih ih' => simp [ih,ih']
  | cancel_pn g => cases g <;> decide
  | cancel_np g => cases g <;> decide
  | braid h => rename_i x y; cases x <;> cases y <;> decide

@[simp] lemma psi_app (α u v : List Lit) : psiW α (u ++ v) = psiW α u ++ psiW α v := by
  induction u with
  | nil => rfl
  | cons l t ih => cases l <;> simp [psiW, ih, List.append_assoc]
@[simp] lemma psi_inv (α w : List Lit) : psiW α (invW w) = invW (psiW α w) := by
  induction w with
  | nil => rfl
  | cons l t ih =>
    have e : invW (l::t) = invW t ++ [l.inv] := by simp [invW]
    rw [e, psi_app, ih]
    cases l <;> simp [psiW, Lit.inv]
@[simp] lemma psi_phi (α w : List Lit) : psiW α (phiW w) = phiW (psiW α w) := by
  induction w with
  | nil => rfl
  | cons l t ih =>
    cases l <;> rename_i g <;> cases g <;>
      simp [phiLit, phiGen, psiW, psiGen, ih]
lemma psi_braid (α : List Lit) (h : BraidCond α) (x y : Gen) (hne : x ≠ y) :
    ArtinEq (psiGen α x ++ psiGen α y ++ psiGen α x)
      (psiGen α y ++ psiGen α x ++ psiGen α y) := by
  have h1 := phi_eq h
  have h2 := phi_eq h1
  simp only [BraidCond, phi_app, phi3] at h h1 h2
  cases x <;> cases y <;> simp_all [psiGen] <;>
    first | exact h | exact h.symm | exact h1 | exact h1.symm | exact h2 | exact h2.symm
lemma psi_eq (α : List Lit) (ha : BraidCond α) {u v : List Lit} (h : ArtinEq u v) :
    ArtinEq (psiW α u) (psiW α v) := by
  induction h with
  | refl => exact .refl _
  | symm _ ih => exact ih.symm
  | trans _ _ ih ih' => exact ih.trans ih'
  | congr_append _ _ ih ih' => simpa using ArtinEq.congr_append ih ih'
  | cancel_pn g => simpa [psiW] using cancel (psiGen α g)
  | cancel_np g => simpa [psiW] using cancel' (psiGen α g)
  | braid h => simpa [psiW, List.append_assoc] using psi_braid α ha _ _ h
lemma exp_psi (α w : List Lit) : expSum (psiW α w) = expSum α * expSum w := by
  induction w with
  | nil => simp [psiW, expSum]
  | cons l t ih =>
    cases l <;> rename_i g <;> cases g <;>
      simp [psiW, psiGen, expSum, ih] <;> ring

def rot : S3 → S3
  | .s01 => .s12 | .s12 => .s02 | .s02 => .s01 | x => x
lemma rot_mul (x y : S3) : rot (S3.mul x y) = S3.mul (rot x) (rot y) := by
  cases x <;> cases y <;> decide
lemma s_phi (w : List Lit) : toS3 (phiW w) = rot (toS3 w) := by
  induction w with
  | nil => rfl
  | cons l t ih => cases l <;> rename_i g <;> cases g <;>
    simp [phiLit, phiGen, toS3, ih, rot_mul, rot, toS3Gen] <;> cases toS3 t <;> decide
def si : S3 → S3 | .r1 => .r2 | .r2 => .r1 | x => x
lemma s_inv (w : List Lit) : toS3 (invW w) = si (toS3 w) := by
  have h := s_eq (cancel w)
  rw [s_app] at h
  generalize toS3 w = x at *
  generalize toS3 (invW w) = y at *
  cases x <;> cases y <;> simp_all [si, S3.mul, toS3]
def parity : S3 → Int | .e | .r1 | .r2 => 0 | _ => 1
lemma s_parity (w : List Lit) : parity (toS3 w) = expSum w % 2 := by
  induction w with
  | nil => decide
  | cons l t ih =>
    cases l <;> rename_i g <;> cases g <;>
      simp only [toS3, toS3Gen, expSum] <;>
      cases h : toS3 t <;> rw [h] at ih <;>
      simp [S3.mul, parity] at ih ⊢ <;> omega

lemma s_psi (α w : List Lit) (h : parity (toS3 α) ≠ 0) :
    parity (toS3 α) ≠ 0 ∧
    (toS3 α = .s01 → toS3 (psiW α w) = toS3 w) ∧
    (toS3 α = .s12 → toS3 (psiW α w) = rot (toS3 w)) ∧
    (toS3 α = .s02 → toS3 (psiW α w) = rot (rot (toS3 w))) := by
  refine ⟨h, ?_, ?_, ?_⟩
  all_goals
    intro ha
    induction w with
    | nil => rfl
    | cons l t ih =>
      cases l <;> rename_i g <;> cases g <;>
        simp [psiW, psiGen, s_phi, s_inv, ha, ih, toS3, toS3Gen, rot_mul, rot, si] <;>
        cases toS3 t <;> decide
lemma odd_ker (α w : List Lit) (h : expSum α % 2 ≠ 0) (hw : InKerPsi α w) :
    toS3 w = .e := by
  have hp : parity (toS3 α) ≠ 0 := by rwa [s_parity]
  have hs := s_eq hw
  obtain ⟨_, ha,hb,hc⟩ := s_psi α w hp
  cases hx : toS3 α <;> simp [hx, parity] at hp ha hb hc
  all_goals
    simp [ha, hb, hc, toS3] at hs
    cases hy : toS3 w <;> simp_all [rot]
lemma even_prod (α : List Lit) (h : expSum α % 2 = 0) :
    toS3 (psiW α (genA ++ invW genB)) = .e := by
  have hp : parity (toS3 α) = 0 := by rwa [s_parity]
  change toS3 (α ++ (invW (phiW α) ++ [])) = .e
  simp only [List.append_nil, s_app, s_inv, s_phi]
  cases hx : toS3 α <;> simp_all [parity, rot, si, S3.mul]

lemma zero_psi (w : List Lit) : psiW [] w = [] := by
  induction w with
  | nil => rfl
  | cons l t ih => cases l <;> rename_i g <;> cases g <;> simpa [psiW, psiGen, phiW, invW] using ih

def flipW (w : List Lit) := w.map Lit.inv
lemma flip_eq {u v : List Lit} (h : ArtinEq u v) : ArtinEq (flipW u) (flipW v) := by
  induction h with
  | refl => exact .refl _
  | symm _ ih => exact ih.symm
  | trans _ _ ih ih' => exact ih.trans ih'
  | congr_append _ _ ih ih' => simpa [flipW] using ArtinEq.congr_append ih ih'
  | cancel_pn g => exact .cancel_np _
  | cancel_np g => exact .cancel_pn _
  | braid h => simpa [flipW, invW, Lit.inv] using inv_eq (.braid h)
lemma flipflip (w : List Lit) : flipW (flipW w) = w := by
  simp [flipW, List.map_map, Function.comp_def]
lemma six_psi (w : List Lit) :
    psiW genA w = w ∧ psiW genB w = phiW w ∧ psiW genC w = phiW (phiW w) ∧
    psiW (invW genA) w = flipW w ∧
    psiW (invW genB) w = phiW (flipW w) ∧
    psiW (invW genC) w = phiW (phiW (flipW w)) := by
  induction w with
  | nil => exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
  | cons l t ih =>
    cases l <;> rename_i g <;> cases g <;>
      simp_all [psiW, psiGen, genA, genB, genC, phiW, phiLit, phiGen, invW, Lit.inv, flipW]

lemma phi_ker (w : List Lit) : ArtinEq (phiW w) [] ↔ ArtinEq w [] := by
  constructor
  · intro h
    have hh := phi_eq (phi_eq h)
    change ArtinEq (phiW (phiW (phiW w))) [] at hh
    simpa only [phi3] using hh
  · exact phi_eq
lemma flip_ker (w : List Lit) : ArtinEq (flipW w) [] ↔ ArtinEq w [] := by
  constructor
  · intro h
    have hh := flip_eq h
    change ArtinEq (flipW (flipW w)) [] at hh
    simpa only [flipflip] using hh
  · exact flip_eq

end OMA.P_mo_514413

open OMA.P_mo_514413

theorem OMA.solution : type_of% @OMA.S_mo_514413.main := by
  refine ⟨fun u v h => ⟨exp_eq h, s_eq h, phi_eq h⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro α ha
    refine ⟨fun u v => psi_eq α ha, psi_app α, fun w => by rw [psi_phi]; exact .refl _, .refl _, ?_, ?_, ?_, ?_⟩
    · intro u v hu hv
      simpa [InKerPsi] using ArtinEq.congr_append hu hv
    · intro w hw
      have hh := inv_eq hw
      change ArtinEq (invW (psiW α w)) [] at hh
      simpa only [InKerPsi, psi_inv] using hh
    · intro g w hw
      simp only [InKerPsi, psi_app, psi_inv] at *
      exact (ArtinEq.congr_append (ArtinEq.congr_append (.refl _) hw) (.refl _)).trans (by simpa using cancel (psiW α g))
    · intro w
      simp only [InKerPsi, psi_phi, phi_ker]
  · intro α ha
    refine ⟨exp_psi α, fun hn => ⟨?_, ?_⟩⟩
    · intro w hw
      have h := exp_eq hw
      rw [exp_psi] at h
      exact (mul_eq_zero.mp h).resolve_left hn
    · intro hw
      have h := exp_eq hw
      simp [genA, exp_psi, expSum] at h
      exact hn h
  · intro α ha ho
    exact ⟨fun w => odd_ker α w ho, fun hw => by have h := odd_ker α _ ho hw; contradiction⟩
  · exact fun α _ => even_prod α
  · exact ⟨.refl _, fun w => by simp [InKerPsi, zero_psi]; exact .refl _⟩
  · intro α h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      constructor
      · first
        | exact .braid (by decide)
        | exact inv_eq (.braid (by decide))
      · intro w
        obtain ⟨h1,h2,h3,h4,h5,h6⟩ := six_psi w
        simp [InKerPsi, h1,h2,h3,h4,h5,h6,phi_ker,flip_ker]
