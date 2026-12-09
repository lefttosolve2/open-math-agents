import Mathlib
namespace TriLower

noncomputable def levelWidth (lev width z : ℝ) : ℝ := if lev = z then width else 0

structure TwoInteriorProfile where
  a : ℝ
  b : ℝ
  c : ℝ
  v : ℝ
  u : ℝ
  w : ℝ
  h : ℝ
  m : ℝ
  n : ℝ
  s : ℝ
  e : ℝ
  f : ℝ
  x : ℝ
  y : ℝ
  z : ℝ
  X : ℝ
  Y : ℝ
  Z : ℝ
  sealed : a+b = 1
  ba : b < a
  cb : c < b
  pos : 0 < c ∧ 0 < v ∧ 0 < u ∧ 0 < w ∧ 0 < h ∧ 0 < e ∧ 0 < f
  caps : u ≤ b ∧ w ≤ c ∧ h ≤ m ∧ h ≤ n ∧ h ≤ s
  order : b-c < c ∧ a-b < c
  xlims : 0 < x ∧ x < b ∧ 0 < X ∧ X < b
  ylims : 0 < y ∧ y < a ∧ 0 < Y ∧ Y < a
  zlims : 0 < z ∧ z < 1-c ∧ 0 < Z ∧ Z < 1-c
  une : v ≠ u ∧ v ≠ w ∧ v ≠ h ∧ u ≠ w ∧ u ≠ h ∧ w ≠ h
  upne : e ≠ b-c ∧ f ≠ b-c ∧ f ≠ a-c ∧ e ≠ a-c ∧ e ≠ f
  cornerAB : (u = b ∧ z = b) ∨ (m = b ∧ n = a ∧ s = h ∧ z = h)
  cornerC : w = c ∨ (n = c ∧ s = 1-c ∧ m = h)
  witness : x+e = b ∧ y = a-z
  ix : ∀ l, 0 < l →
    levelWidth b a l + levelWidth c (b-c) l + levelWidth x e l + levelWidth X f l =
    levelWidth b v l + levelWidth u u l + levelWidth c w l + levelWidth m h l
  jy : ∀ l, 0 < l →
    levelWidth a b l + levelWidth c (a-c) l + levelWidth y e l + levelWidth Y f l =
    levelWidth v v l + levelWidth a u l + levelWidth w w l + levelWidth n h l
  kz : ∀ l, 0 < l →
    levelWidth (1-c) c l + levelWidth a (b-c) l + levelWidth b (a-c) l +
    levelWidth z e l + levelWidth Z f l =
    levelWidth a v l + levelWidth b u l + levelWidth (1-c) w l + levelWidth s h l
  full : m = x → u ≠ x → X ≠ x → e = h → n = y+h ∧ s = z+h

private theorem iw0 {r v l : ℝ} (neq : r ≠ l) : levelWidth r v l = 0 := if_neg neq
@[simp] private theorem iw1 (r v : ℝ) : levelWidth r v r = v := if_pos rfl

private theorem off_support {x v l : ℝ} (h : levelWidth x v l ≠ 0) : x = l := by
  by_contra hh; exact h (iw0 hh)

theorem twoInteriorProfile_impossible (D : TwoInteriorProfile) : False := by
  rcases D with ⟨a,b,c,v,u,w,h,m,n,s,e,f,x,y,z,X,Y,Z,ab,ba,cb,pos,caps,ord,xl,yl,zl,
    une,upne,AB,C,win,ix,jy,kz,full⟩
  obtain ⟨cp,vp,up,wp,hp,ep,fp⟩ := pos
  obtain ⟨ub,wc,hm,hn,hs⟩ := caps
  obtain ⟨pc,dc⟩ := ord
  obtain ⟨xp,xb,Xp,Xb⟩ := xl
  obtain ⟨yp,ya,Yp,Ya⟩ := yl
  obtain ⟨zp,zc,Zp,Zc⟩ := zl
  obtain ⟨vu,vw,vh,uw,uh,wh⟩ := une
  obtain ⟨epc,fpc,fqc,eqc,ef⟩ := upne
  obtain ⟨xe,yz⟩ := win
  have bp : 0 < b := lt_trans cp cb
  have ap : 0 < a := lt_trans bp ba
  have cx : c ≠ x := fun hh => epc (by linarith)
  have bx : b ≠ x := (ne_of_lt xb).symm
  have xc := Ne.symm cx
  have bc := (ne_of_lt cb).symm
  have ac : a ≠ c := (ne_of_lt (lt_trans cb ba)).symm
  have bx' := ne_of_lt xb
  have Bx := ne_of_lt Xb
  have cy := ne_of_lt ya
  have cY := ne_of_lt Ya
  have zA : a < 1-c := by linarith
  have zB : b < 1-c := by linarith
  have cornerA := ix b bp
  simp only [iw1,iw0 (ne_of_lt cb),iw0 bx',iw0 Bx,add_zero] at cornerA
  have cornerB := jy a ap
  have va : v < a := by
    by_contra bad
    have hv : 0 ≤ levelWidth u u b := by unfold levelWidth; split <;> linarith
    have hh : 0 ≤ levelWidth m h b := by unfold levelWidth; split <;> linarith
    have : v ≤ a := by linarith
    have ve : v = a := by linarith
    have cc := jy a ap
    simp only [iw0 ac.symm,iw0 cy,iw0 cY,ve,iw1,add_zero] at cc
    have ss : 0 ≤ levelWidth w w a := by unfold levelWidth; split <;> linarith
    have tt : 0 ≤ levelWidth n h a := by unfold levelWidth; split <;> linarith
    linarith
  have wa : w < a := by linarith
  simp only [iw1,iw0 ac.symm,iw0 cy,iw0 cY,iw0 (ne_of_lt va),iw0 (ne_of_lt wa),add_zero,zero_add] at cornerB
  have cornerC := kz (1-c) (by linarith)
  simp only [iw1,iw0 (ne_of_lt zA),iw0 (ne_of_lt zB),iw0 (ne_of_lt zc),iw0 (ne_of_lt Zc),add_zero,zero_add] at cornerC
  have xat := ix x xp
  simp only [iw0 bx,iw0 cx,iw1,zero_add,add_zero] at xat
  have cat := ix c cp
  simp only [iw0 bc,iw0 xc,iw1,zero_add,add_zero] at cat
  have nn (r g l : ℝ) (hg : 0 ≤ g) : 0 ≤ levelWidth r g l := by unfold levelWidth; split <;> linarith
  by_cases ub' : u = b
  · subst u
    by_cases wc' : w = c
    · subst w
      have mx : m = x := by
        apply off_support (v:=h)
        intro hh
        rw [iw0 bx,hh] at xat
        linarith [nn X f x fp.le]
      subst m
      rw [iw1,iw0 xb.ne,add_zero] at cornerA
      have vc : v < c := by linarith
      rw [iw0 bc,iw0 xc] at cat
      have Xc : X = c := off_support (v:=f) (by intro hh; rw [hh] at cat; linarith)
      subst X
      rw [iw0 cx,iw0 bx,iw1] at xat
      have eh : e = h := by linarith
      have zb : z = b := by rcases AB with h|h <;> grind
      obtain ⟨ny,sz⟩ := full rfl bx cx eh
      have yv : y = v := by linarith
      have vv := jy v vp
      have nv : n ≠ v := by linarith
      simp only [iw0 (ne_of_lt va).symm,iw0 (ne_of_lt vc).symm,yv,iw1,iw0 nv,add_zero,zero_add] at vv
      have hv : h < v := lt_of_le_of_ne (by linarith [nn Y f v fp.le]) vh.symm
      have sb : b < s := by linarith
      have sa : s < a := by linarith
      have ss := kz s (lt_trans bp sb)
      simp only [iw0 (ne_of_lt (lt_trans sa zA)).symm,iw0 (ne_of_lt sa).symm,
        iw0 (ne_of_lt sb),zb,iw1,zero_add,add_zero] at ss
      exact ef (by unfold levelWidth at ss; split at ss <;> linarith)
    · obtain ⟨nc,sc,mh⟩ := C.resolve_left wc'
      have hv : h < c := by rw [sc,iw1] at cornerC; linarith
      have mx : m = x := off_support (v:=h) (by
        intro hh; rw [iw0 bx,hh] at xat; linarith [nn X f x fp.le])
      have mb : m ≠ b := by linarith
      rw [iw1,iw0 mb] at cornerA
      have vd : v = a-b := by linarith
      have vc : v < c := by linarith
      have zb : z = b := by rcases AB with hh|hh <;> grind
      have yv : y = v := by linarith
      have vv := jy v vp
      simp only [iw0 (ne_of_lt va).symm,iw0 (ne_of_lt vc).symm,yv,iw1,iw0 vw.symm,nc,zero_add,add_zero] at vv
      have ww := jy w wp
      simp only [iw0 (ne_of_lt wa).symm,yv,iw0 vw,iw1,nc,iw0 (Ne.symm wc'),zero_add,add_zero] at ww
      have Yw : Y = w := off_support (v:=f) (by intro hh; rw [hh] at ww; linarith)
      rw [Yw,iw1] at ww
      rw [Yw,iw0 vw.symm] at vv
      have ev : e = v := by linarith
      have hh := ix h hp
      have bh : b ≠ h := by linarith
      have ch : c ≠ h := by linarith
      have xh : x = h := by linarith
      simp only [iw0 bh,iw0 ch,xh,mh,iw1,zero_add,add_zero] at hh
      have Xh : X = h := off_support (v:=f) (by intro ht; rw [ht] at hh; exact vh (by linarith))
      rw [Xh,iw0 ch.symm,iw0 bc,mh,iw0 ch.symm] at cat
      exact fpc (by linarith)
  · obtain ⟨mb,na,sh,zh⟩ := AB.resolve_left (fun hh => ub' hh.1)
    rw [na,iw1] at cornerB
    have wc' : w = c := by
      rcases C with h|h
      · exact h
      · linarith [h.1]
    subst w
    have ux : u = x := by
      apply off_support (v:=u); intro hh; rw [hh,mb,iw0 bx] at xat
      linarith [nn X f x fp.le]
    have uc : u ≠ c := uw
    rw [iw0 uc,mb,iw0 bc] at cat
    have Xc : X = c := off_support (v:=f) (by intro hh; rw [hh] at cat; linarith)
    rw [Xc,iw0 cx,←ux,iw1,mb,iw0 (Ne.symm ub')] at xat
    exact uh (by linarith)

end TriLower
