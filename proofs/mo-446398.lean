import OMAStatements.S_mo_446398
open OMA.S_mo_446398
noncomputable section

private theorem collinear (d e E F : ℂ) (hd : nz d e) (he : d*F-e*E = 0) :
    ∃ h : ℂ, E = h*d ∧ F = h*e := by
  rcases hd with hd|he'
  · refine ⟨E/d, by field_simp, ?_⟩
    field_simp
    linear_combination he
  · refine ⟨F/e, ?_, by field_simp⟩
    field_simp
    linear_combination -he

private theorem normal (x y : V) (H : springer x y) :
    ∃ m n a r A h l, ruled x y m n a r A h l ∧ a*l = 0 := by
  obtain ⟨⟨hx,hy⟩,_,hq,hp,hxD,k,hyD⟩ := H
  rcases x with ⟨t,a,b,c,z,d,e⟩
  rcases y with ⟨s,A,B,C,Z,E,F⟩
  simp [D,zeroV] at hxD
  obtain ⟨rfl,ht,rfl,hb⟩ := hxD
  subst t b
  simp [D,sm] at hyD
  obtain ⟨rfl,hka,rfl,hB⟩ := hyD
  have hB' : B = -(k*e) := by linear_combination -hB
  subst B
  simp [sqZero] at hq
  have eq := hp.2.2.1
  simp at eq
  have hs : s = 0 := by
    apply sq_eq_zero_iff.mp
    linear_combination (hq + k*eq - s*hka) / 3
  subst s
  simp at hka eq
  by_cases hde : nz d e
  · obtain ⟨h,rfl,rfl⟩ := collinear d e E F hde (by linear_combination -eq)
    refine ⟨d,e,a,1,A,h,k,⟨hde,by simp [vec],by simp [vec,neg_mul],?_⟩,?_⟩
    · simp [nz]
      by_contra! hbad
      obtain ⟨heq,rfl⟩ := hbad
      apply hy h
      simp [sm]
      all_goals grind
    · grind
  · simp [nz] at hde
    obtain ⟨rfl,rfl⟩ := hde
    simp [zeroV] at hx
    have hef : nz E F := by
      by_contra hn
      simp [nz] at hn
      apply hy (A/a)
      simp [sm,hn.1,hn.2,hx]
    refine ⟨E,F,a,0,A,1,0,⟨hef,by simp [vec],by simp [vec],?_⟩,by simp⟩
    simpa [nz] using hx

private theorem cancelDir {m n a b : ℂ} (hw : nz m n)
    (h : a*m = b*m) (g : a*n = b*n) : a = b := by
  rcases hw with h'|h'
  · exact mul_right_cancel₀ h' h
  · exact mul_right_cancel₀ h' g

private theorem back {x y : V} {m n a r A h l : ℂ}
    (H : ruled x y m n a r A h l) (hal : a*l = 0) : springer x y := by
  obtain ⟨hw,rfl,rfl,hi⟩ := H
  refine ⟨⟨?_,?_⟩,?_,?_,?_,?_,?_⟩
  · intro he
    simp only [vec,zeroV,V.mk.injEq] at he
    have hr : r = 0 := cancelDir hw (by simpa using he.2.2.2.2.2.1)
      (by simpa using he.2.2.2.2.2.2)
    simp [nz,hr,he.2.1] at hi
  · intro k he
    simp only [vec,sm,V.mk.injEq] at he
    obtain ⟨_,ha,hb,hc,_,hd,he⟩ := he
    have hl : l = 0 := cancelDir hw (by simpa using hc) (by simpa using hb)
    have hh : h = k*r := cancelDir hw (by rwa [mul_assoc]) (by rwa [mul_assoc])
    simp [nz,hl,hh,ha] at hi
    apply hi
    ring
  · simp [sqZero,vec]
  · simp [sqZero,vec]
    ring
  · rcases mul_eq_zero.mp hal with ha|hl
    · subst a
      simp [annihilate,vec]
      constructor <;> ring
    · subst l
      simp [annihilate,vec]
      ring
  · simp [D,vec,zeroV]
  · by_cases hl : l = 0
    · exact ⟨0, by simp [hl,sm,D,vec]⟩
    have ha := (mul_eq_zero.mp hal).resolve_right hl
    have hr : r ≠ 0 := by
      intro hr
      simp [nz,hr,ha] at hi
    refine ⟨l/r, ?_⟩
    simp [sm,D,vec,ha]
    constructor <;> field_simp

private theorem firstPlane (m n a r A h : ℂ) (hd : a*h-r*A ≠ 0) :
    plane (vec m n a r 0) (vec m n A h 0) =
      plane (vec m n 0 1 0) (vec m n 1 0 0) := by
  ext z
  constructor
  · rintro ⟨s,t,rfl⟩
    exact ⟨s*r+t*h,s*a+t*A,by simp [lin,vec] ; constructor <;> ring⟩
  · rintro ⟨s,t,rfl⟩
    refine ⟨(t*h-s*A)/(a*h-r*A),(s*a-t*r)/(a*h-r*A),?_⟩
    simp [lin,vec]
    repeat' apply And.intro
    all_goals have hi := inv_mul_cancel₀ hd
    all_goals simp only [div_eq_mul_inv]
    · linear_combination -t*hi
    · linear_combination -s*m*hi
    · linear_combination -s*n*hi

private theorem secondPlane (m n r A h l : ℂ) (hr : r ≠ 0) :
    plane (vec m n 0 r 0) (vec m n A h l) =
      plane (vec m n 0 1 0) (vec m n A 0 l) := by
  ext z
  constructor
  · rintro ⟨s,t,rfl⟩
    refine ⟨s*r+t*h,t,?_⟩
    simp [lin,vec]
    repeat' apply And.intro
    all_goals ring
  · rintro ⟨s,t,rfl⟩
    refine ⟨(s-t*h)/r,t,?_⟩
    simp [lin,vec]
    repeat' apply And.intro
    all_goals field_simp; ring

private theorem cover (L P : Set V) :
    fibre L P ↔ ∃ m n a r b l, atlas m n a r b l ∧ (L,P) = flag m n a r b l := by
  constructor
  · rintro ⟨x,y,H,rfl,rfl⟩
    obtain ⟨m,n,a,r,A,h,l,⟨hw,rfl,rfl,hi⟩,hal⟩ := normal x y H
    rcases mul_eq_zero.mp hal with ha|hl
    · subst a
      have hr : r ≠ 0 := by intro hr; simp [nz,hr] at hi
      have hb : nz A l := by
        by_contra hn
        simp [nz] at hn
        simp [nz,hn.1,hn.2] at hi
      exact ⟨m,n,0,r,A,l,⟨hw,Or.inr hr,hb,Or.inr rfl⟩,
        Prod.ext rfl (secondPlane m n r A h l hr)⟩
    · subst l
      have hd : a*h-r*A ≠ 0 := by simpa [nz] using hi
      have hx : nz a r := by
        by_contra hn
        simp [nz] at hn
        simp [hn.1,hn.2] at hd
      exact ⟨m,n,a,r,1,0,⟨hw,hx,Or.inl one_ne_zero,Or.inl rfl⟩,
        Prod.ext rfl (firstPlane m n a r A h hd)⟩
  · rintro ⟨m,n,a,r,b,l,⟨hw,hx,hb,hbr⟩,he⟩
    simp only [flag,Prod.mk.injEq] at he
    obtain ⟨rfl,rfl⟩ := he
    by_cases ha : a = 0
    · subst a
      have hr := hx.resolve_left (not_not.mpr rfl)
      refine ⟨_,_,back (m:=m) (n:=n) (a:=0) (r:=r) (A:=b) (h:=0) (l:=l)
        ⟨hw,rfl,rfl,?_⟩ (by simp),rfl,(secondPlane m n r b 0 l hr).symm⟩
      simpa [nz,hr] using hb
    · have hl := hbr.resolve_right ha
      subst l
      have hb' : b ≠ 0 := by simpa [nz] using hb
      refine ⟨_,_,back (m:=m) (n:=n) (a:=a) (r:=r) (A:=0) (h:=1) (l:=0)
        ⟨hw,rfl,rfl,by simp [nz,ha]⟩ (by simp),rfl,?_⟩
      rw [firstPlane m n a r 0 1 (by simpa using ha),
          firstPlane m n 0 1 b 0 (by simpa using hb')]

private theorem line_self (x : V) : x ∈ line x :=
  ⟨1, by cases x; simp [sm]⟩

private theorem left_self (x y : V) : x ∈ plane x y :=
  ⟨1,0,by cases x; simp [lin]⟩

private theorem right_self (x y : V) : y ∈ plane x y :=
  ⟨0,1,by cases y; simp [lin]⟩

private theorem recover {m n a r b l M N A R B K : ℂ}
    (h : atlas m n a r b l) (H : atlas M N A R B K)
    (he : flag m n a r b l = flag M N A R B K) :
    transition m n a r b l M N A R B K := by
  obtain ⟨hw,_,_,_⟩ := h
  obtain ⟨hW,hX,hY,_⟩ := H
  simp only [flag,Prod.mk.injEq] at he
  obtain ⟨hL,hP⟩ := he
  have hv := left_self (vec M N 0 1 0) (vec M N B 0 K)
  have hy := right_self (vec M N 0 1 0) (vec M N B 0 K)
  have hx := line_self (vec M N A R 0)
  rw [← hP] at hv hy
  rw [← hL] at hx
  obtain ⟨z,_,hz⟩ := hv
  have hm := congrArg V.e hz
  have hn := congrArg V.f hz
  simp [vec,lin] at hm hn
  subst M N
  have hz' : z ≠ 0 := by intro h0; simp [nz,h0] at hW
  refine ⟨z,hz',rfl,rfl,?_,?_⟩
  · obtain ⟨s,hs⟩ := hx
    have ha := congrArg V.a hs
    have he := congrArg V.e hs
    have hf := congrArg V.f hs
    simp only [vec,sm] at ha he hf
    have hr : R*z = s*r := cancelDir hw (by simpa only [mul_assoc] using he)
      (by simpa only [mul_assoc] using hf)
    refine ⟨s,?_,ha,hr⟩
    intro h0
    simp [h0,hz'] at ha hr
    exact (hX.elim (· ha) (· hr))
  · obtain ⟨_,t,ht⟩ := hy
    have hb := congrArg V.a ht
    have he := congrArg V.c ht
    have hf := congrArg V.b ht
    simp [vec,lin] at hb he hf
    have hl : K*z = t*l := cancelDir hw (by simpa only [mul_assoc] using he)
      (by simpa only [mul_assoc] using hf)
    refine ⟨t,?_,hb,hl⟩
    intro h0
    simp [h0,hz'] at hb hl
    exact (hY.elim (· hb) (· hl))

private theorem compatible {m n a r b l M N A R B K : ℂ}
    (H : transition m n a r b l M N A R B K) :
    flag m n a r b l = flag M N A R B K := by
  obtain ⟨z,hz,rfl,rfl,⟨s,hs,rfl,hr⟩,⟨t,ht,rfl,hl⟩⟩ := H
  have hR : R = s*r/z := (eq_div_iff hz).mpr hr
  have hK : K = t*l/z := (eq_div_iff hz).mpr hl
  subst R K
  apply Prod.ext
  · change line _ = line _
    ext x
    constructor
    · rintro ⟨u,rfl⟩
      refine ⟨u/s,?_⟩
      simp [sm,vec]
      repeat' apply And.intro
      all_goals field_simp
    · rintro ⟨u,rfl⟩
      refine ⟨u*s,?_⟩
      simp [sm,vec]
      repeat' apply And.intro
      all_goals field_simp
  · change plane _ _ = plane _ _
    ext x
    constructor
    · rintro ⟨u,v,rfl⟩
      refine ⟨u/z,v/t,?_⟩
      simp [lin,vec]
      repeat' apply And.intro
      all_goals field_simp
    · rintro ⟨u,v,rfl⟩
      refine ⟨u*z,v*t,?_⟩
      simp [lin,vec]
      repeat' apply And.intro
      all_goals field_simp

open Filter Topology

private theorem vec_limit {m n a r l : ℂ} {M N A R K : ℕ → ℂ}
    (hm : Tendsto M atTop (𝓝 m)) (hn : Tendsto N atTop (𝓝 n))
    (ha : Tendsto A atTop (𝓝 a)) (hr : Tendsto R atTop (𝓝 r))
    (hl : Tendsto K atTop (𝓝 l)) :
    tends (fun i => vec (M i) (N i) (A i) (R i) (K i)) (vec m n a r l) :=
  ⟨tendsto_const_nhds,ha,hl.neg.mul hn,hl.mul hm,tendsto_const_nhds,hr.mul hm,hr.mul hn⟩

private theorem liftA {m n a r b l : ℂ} (h : atlas m n a r b l) (ha : a ≠ 0) :
    springer (vec m n a r 0) (vec m n 0 1 0) ∧
    flag m n a r b l = (line (vec m n a r 0),plane (vec m n a r 0) (vec m n 0 1 0)) := by
  obtain ⟨hw,_,hb,hbr⟩ := h
  have hl := hbr.resolve_right ha
  subst l
  have hb' : b ≠ 0 := by simpa [nz] using hb
  refine ⟨back (m:=m) (n:=n) (a:=a) (r:=r) (A:=0) (h:=1) (l:=0)
    ⟨hw,rfl,rfl,by simp [nz,ha]⟩ (by simp),Prod.ext rfl ?_⟩
  simp only [flag]
  rw [firstPlane m n a r 0 1 (by simpa using ha),
      firstPlane m n 0 1 b 0 (by simpa using hb')]

private theorem liftR {m n a r b l : ℂ} (h : atlas m n a r b l) (hr : r ≠ 0) :
    springer (vec m n a r 0) (vec m n b 0 l) ∧
    flag m n a r b l = (line (vec m n a r 0),plane (vec m n a r 0) (vec m n b 0 l)) := by
  obtain ⟨hw,_,hb,hbr⟩ := h
  refine ⟨back (m:=m) (n:=n) (a:=a) (r:=r) (A:=b) (h:=0) (l:=l)
    ⟨hw,rfl,rfl,by simpa [nz,hr] using hb⟩ (by rcases hbr with h|h <;> simp [h]),Prod.ext rfl ?_⟩
  simp only [flag]
  rcases hbr with hl|ha
  · subst l
    have hb' : b ≠ 0 := by simpa [nz] using hb
    rw [firstPlane m n a r b 0 (by simp [hr,hb']),
        firstPlane m n 0 1 b 0 (by simpa using hb')]
  · subst a
    exact (secondPlane m n r b 0 l hr).symm

private theorem forwardOpen {U} (H : frameOpen U) : atlasOpen U := by
  intro m n a r b l h hu M N A R B K hm hn ha hr hb hl hi
  have hx := vec_limit hm hn ha hr (tendsto_const_nhds (x:=(0:ℂ)))
  rcases h.2.1 with h0|h0
  · have ev := ha.eventually_ne h0
    rw [(liftA h h0).2] at hu
    have hy := vec_limit hm hn (tendsto_const_nhds (x:=(0:ℂ)))
      (tendsto_const_nhds (x:=(1:ℂ))) (tendsto_const_nhds (x:=(0:ℂ)))
    have result := H _ _ (liftA h h0).1 hu _ _ hx hy
      ((hi.and ev).mono fun _ g => (liftA g.1 g.2).1)
    filter_upwards [result,hi,ev] with i u g f
    rwa [(liftA g f).2]
  · have ev := hr.eventually_ne h0
    rw [(liftR h h0).2] at hu
    have hy := vec_limit hm hn hb (tendsto_const_nhds (x:=(0:ℂ))) hl
    have result := H _ _ (liftR h h0).1 hu _ _ hx hy
      ((hi.and ev).mono fun _ g => (liftR g.1 g.2).1)
    filter_upwards [result,hi,ev] with i u g f
    rwa [(liftR g f).2]

private theorem canonical {x y : V} {m n a r A h l : ℂ}
    (H : ruled x y m n a r A h l) (hal : a*l = 0) :
    atlas m n a r (r*A-a*h) (r*l) ∧
    (line x,plane x y) = flag m n a r (r*A-a*h) (r*l) := by
  obtain ⟨hw,rfl,rfl,hi⟩ := H
  have hb : nz (r*A-a*h) (r*l) := by
    unfold nz at *
    rw [← neg_sub]
    simpa only [ne_eq,neg_eq_zero] using hi
  have hx : nz a r := by
    by_contra hn
    simp [nz] at hn
    simp [nz,hn.1,hn.2] at hi
  refine ⟨⟨hw,hx,hb,by rcases mul_eq_zero.mp hal with h|h <;> simp [h]⟩,?_⟩
  rcases mul_eq_zero.mp hal with ha|hl
  · subst a
    have hr : r ≠ 0 := by simpa [nz] using hx
    rw [secondPlane m n r A h l hr]
    apply compatible (m:=m) (n:=n) (a:=0) (r:=r) (b:=A) (l:=l)
    exact ⟨1,one_ne_zero,by simp,by simp,⟨1,one_ne_zero,by simp,by simp⟩,
      ⟨r,hr,by simp,by simp⟩⟩
  · subst l
    have hd : a*h-r*A ≠ 0 := by simpa [nz] using hi
    have hd' : r*A-a*h ≠ 0 := by simpa [nz] using hb
    simp only [flag,mul_zero]
    rw [firstPlane m n a r A h hd, firstPlane m n 0 1 (r*A-a*h) 0 (by simpa only [zero_mul,one_mul,zero_sub,ne_eq,neg_eq_zero] using hd')]

private def pr (j : Bool) (x : V) := if j then x.e else x.f
private def tr (j : Bool) (x : V) := if j then x.c else -x.b
private def pick (i : Bool) (x y : V) := if i then x else y

private def chart (x y : V) (m n a r b l : ℂ) : Prop :=
  atlas m n a r b l ∧ (line x,plane x y) = flag m n a r b l

private theorem rescale {x y : V} {m n a r b l : ℂ} (h : chart x y m n a r b l)
    (z q : ℂ) (hn : z*q ≠ 0) :
    chart x y (z*m) (z*n) (a*(z*q)) (r*q) (b*q*(z*q)) (l*q*q) := by
  have hz := left_ne_zero_of_mul hn
  have hq := right_ne_zero_of_mul hn
  obtain ⟨⟨hw,hx,hy,hbr⟩,he⟩ := h
  refine ⟨⟨?_,?_,?_,?_⟩,he.trans (compatible ?_)⟩
  · simpa [nz,hz] using hw
  · simpa [nz,hz,hq] using hx
  · simpa [nz,hz,hq] using hy
  · rcases hbr with h|h <;> simp [h]
  · exact ⟨z,hz,rfl,rfl,⟨z*q,hn,by ring,by ring⟩,
      ⟨q*(z*q),mul_ne_zero hq hn,by ring,by ring⟩⟩

private theorem extractChart {x y : V} (H : springer x y) (i j : Bool)
    (hn : pr j (pick i x y) ≠ 0) :
    chart x y (pick i x y).e (pick i x y).f (x.a*pr j (pick i x y)) (pr j x)
      ((pr j x*y.a-x.a*pr j y)*pr j (pick i x y)) (pr j x*tr j y) := by
  obtain ⟨m,n,a,r,A,h,l,Hr,hal⟩ := normal x y H
  have hc : chart x y m n a r (r*A-a*h) (r*l) := canonical Hr hal
  obtain ⟨_,rfl,rfl,_⟩ := Hr
  let q := if j then m else n
  let z := if i then r else h
  have hp : pr j (pick i (vec m n a r 0) (vec m n A h l)) = z*q := by
    cases i <;> cases j <;> rfl
  rw [hp] at hn ⊢
  have he : (pick i (vec m n a r 0) (vec m n A h l)).e = z*m := by cases i <;> rfl
  have hf : (pick i (vec m n a r 0) (vec m n A h l)).f = z*n := by cases i <;> rfl
  have hx : pr j (vec m n a r 0) = r*q := by cases j <;> rfl
  have hy : pr j (vec m n A h l) = h*q := by cases j <;> rfl
  have ht : tr j (vec m n A h l) = l*q := by cases j <;> simp [tr,vec,q]
  rw [he,hf,hx,hy,ht]
  simp only [vec]
  rw [show r*q*A-a*(h*q) = (r*A-a*h)*q by ring,
      show r*q*(l*q) = r*l*q*q by ring]
  exact rescale hc z q hn

private theorem existsChart {x y : V} (H : springer x y) :
    ∃ i j, pr j (pick i x y) ≠ 0 := by
  obtain ⟨m,n,a,r,A,h,l,⟨hw,rfl,rfl,hi⟩,_⟩ := normal x y H
  have hr : nz r h := by
    by_contra hn
    simp [nz] at hn
    simp [nz,hn.1,hn.2] at hi
  rcases hr with hr|hr <;> rcases hw with hw|hw
  · exact ⟨true,true,mul_ne_zero hr hw⟩
  · exact ⟨true,false,mul_ne_zero hr hw⟩
  · exact ⟨false,true,mul_ne_zero hr hw⟩
  · exact ⟨false,false,mul_ne_zero hr hw⟩

private theorem reverseOpen {U} (H : atlasOpen U) : frameOpen U := by
  intro x y h hu X Y hx hy hi
  obtain ⟨i,j,hn⟩ := existsChart h
  have hc := extractChart h i j hn
  rw [hc.2] at hu
  have hw : tends (fun k => pick i (X k) (Y k)) (pick i x y) := by
    cases i
    · exact hy
    · exact hx
  have proj : ∀ {Z z}, tends Z z → Tendsto (fun k => pr j (Z k)) atTop (𝓝 (pr j z)) := by
    intro Z z hz
    cases j
    · exact hz.2.2.2.2.2.2
    · exact hz.2.2.2.2.2.1
  have ht : Tendsto (fun k => tr j (Y k)) atTop (𝓝 (tr j y)) := by
    cases j
    · exact hy.2.2.1.neg
    · exact hy.2.2.2.1
  have hv := (proj hw).eventually_ne hn
  have ev := (hi.and hv).mono fun _ g => extractChart g.1 i j g.2
  have res := H _ _ _ _ _ _ hc.1 hu _ _ _ _ _ _ hw.2.2.2.2.2.1 hw.2.2.2.2.2.2
    (hx.2.1.mul (proj hw)) (proj hx)
    ((((proj hx).mul hy.2.1).sub (hx.2.1.mul (proj hy))).mul (proj hw))
    ((proj hx).mul ht) (ev.mono fun _ g => g.1)
  filter_upwards [res,ev] with k hk g
  rwa [g.2]

private theorem centralDer (p q r s u w : ℂ) : derivation (central p q r s u w) := by
  unfold derivation
  refine ⟨?_,?_,?_⟩
  all_goals
    intros
    simp only [central,lin,scalarPart,crossPart,V.mk.injEq]
    repeat' apply And.intro
    all_goals ring

private theorem exceptional : exceptionalExample := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · have he : D = central 0 0 0 0 0 1 := by
      funext x
      simp [D,central]
    rw [he]
    exact centralDer _ _ _ _ _ _
  · intro x
    simp [D,zeroV]
  · exact ⟨⟨0,0,0,0,1,0,0⟩,by norm_num [D,zeroV]⟩
  · intro p q r s u w
    refine ⟨centralDer _ _ _ _ _ _,?_⟩
    intro x
    simp [D,central]
    repeat' apply And.intro
    all_goals ring
  · intro p q r s u w h
    have h1 := h ⟨0,0,1,0,0,0,0⟩
    have h2 := h ⟨0,0,0,1,0,0,0⟩
    have h3 := h ⟨0,0,0,0,1,0,0⟩
    simp [central,zeroV] at h1 h2 h3
    tauto

private theorem genA : base^2 ∈ surfaceA ∧ u^2-base*u ∈ surfaceA ∧ v ∈ surfaceA := by
  unfold surfaceA
  refine ⟨Ideal.subset_span ?_,Ideal.subset_span ?_,Ideal.subset_span ?_⟩ <;> simp

private theorem genB : base^2 ∈ surfaceB ∧ v^2-base*v ∈ surfaceB ∧ u ∈ surfaceB := by
  unfold surfaceB
  refine ⟨Ideal.subset_span ?_,Ideal.subset_span ?_,Ideal.subset_span ?_⟩ <;> simp

private theorem genT : base^2 ∈ totalIdeal ∧ u^2-base*u ∈ totalIdeal ∧
    v^2-base*v ∈ totalIdeal ∧ u*v ∈ totalIdeal := by
  unfold totalIdeal
  refine ⟨Ideal.subset_span ?_,Ideal.subset_span ?_,Ideal.subset_span ?_,Ideal.subset_span ?_⟩
    <;> simp

private theorem quad (I : Ideal Poly) {x : Poly} (h : x ∈ I) : x^2-base*x ∈ I := by
  rw [sq]
  exact I.sub_mem (I.mul_mem_left _ h) (I.mul_mem_left _ h)

private theorem belowA : totalIdeal ≤ surfaceA := by
  rw [totalIdeal,Ideal.span_le]
  simp only [Set.insert_subset_iff,Set.singleton_subset_iff,SetLike.mem_coe]
  exact ⟨genA.1, genA.2.1, quad _ genA.2.2, surfaceA.mul_mem_left _ genA.2.2⟩

private theorem belowB : totalIdeal ≤ surfaceB := by
  rw [totalIdeal,Ideal.span_le]
  simp only [Set.insert_subset_iff,Set.singleton_subset_iff,SetLike.mem_coe]
  exact ⟨genB.1,quad _ genB.2.2,genB.2.1,Ideal.mul_mem_right _ _ genB.2.2⟩

private theorem section_eq : sectionIdeal = surfaceA ⊔ surfaceB := by
  have hs : base^2 ∈ sectionIdeal ∧ u ∈ sectionIdeal ∧ v ∈ sectionIdeal := by
    unfold sectionIdeal
    refine ⟨Ideal.subset_span ?_,Ideal.subset_span ?_,Ideal.subset_span ?_⟩ <;> simp
  apply le_antisymm
  · rw [sectionIdeal,Ideal.span_le]
    simp only [Set.insert_subset_iff,Set.singleton_subset_iff,SetLike.mem_coe]
    exact ⟨(le_sup_left : surfaceA ≤ surfaceA ⊔ surfaceB) genA.1,
      (le_sup_right : surfaceB ≤ surfaceA ⊔ surfaceB) genB.2.2,
      (le_sup_left : surfaceA ≤ surfaceA ⊔ surfaceB) genA.2.2⟩
  · apply sup_le
    · rw [surfaceA,Ideal.span_le]
      simp only [Set.insert_subset_iff,Set.singleton_subset_iff,SetLike.mem_coe]
      exact ⟨hs.1,quad _ hs.2.1,hs.2.2⟩
    · rw [surfaceB,Ideal.span_le]
      simp only [Set.insert_subset_iff,Set.singleton_subset_iff,SetLike.mem_coe]
      exact ⟨hs.1,quad _ hs.2.2,hs.2.1⟩

private def eraseV : Poly →+* Poly :=
  MvPolynomial.eval₂Hom MvPolynomial.C (fun i => if i = 2 then 0 else MvPolynomial.X i)

private theorem eraseA : surfaceA ≤ Ideal.comap eraseV totalIdeal := by
  rw [surfaceA,Ideal.span_le]
  simp only [Set.insert_subset_iff,Set.singleton_subset_iff,SetLike.mem_coe,Ideal.mem_comap]
  have ht : eraseV base = base := by simp [eraseV,base]
  have hu : eraseV u = u := by simp [eraseV,u]
  have hv : eraseV v = 0 := by simp [eraseV,v]
  rw [map_pow,ht,map_sub,map_pow,hu,map_mul,ht,hu,hv]
  exact ⟨genT.1,genT.2.1,totalIdeal.zero_mem⟩

private theorem difference (p : Poly) : v ∣ p - eraseV p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [eraseV]
  | add p q hp hq =>
    rw [map_add, add_sub_add_comm]
    exact dvd_add hp hq
  | mul_X p i hp =>
    rw [map_mul]
    by_cases h : i = 2
    · subst i
      simp [eraseV,v]
    · have he : eraseV (MvPolynomial.X i) = MvPolynomial.X i := by simp [eraseV,h]
      rw [he,← sub_mul]
      exact dvd_mul_of_dvd_left hp _

private theorem both {p : Poly} (ha : p ∈ surfaceA) (hb : p ∈ surfaceB) :
    p ∈ totalIdeal := by
  have inc : surfaceB ≤ totalIdeal ⊔ Ideal.span {u} := by
    rw [surfaceB,Ideal.span_le]
    simp only [Set.insert_subset_iff,Set.singleton_subset_iff,SetLike.mem_coe]
    have ht : totalIdeal ≤ totalIdeal ⊔ Ideal.span {u} := le_sup_left
    exact ⟨ht genT.1,ht genT.2.2.1,
      (le_sup_right : Ideal.span {u} ≤ totalIdeal ⊔ Ideal.span {u})
        (Ideal.subset_span (by simp))⟩
  obtain ⟨x,hx,y,hy,hxy⟩ := Submodule.mem_sup.mp (inc hb)
  obtain ⟨q,rfl⟩ := Ideal.mem_span_singleton.mp hy
  have hq : u*q ∈ surfaceA := by
    rw [← hxy] at ha
    exact (surfaceA.add_mem_iff_right (belowA hx)).mp ha
  have he : eraseV (u*q) ∈ totalIdeal := eraseA hq
  have hu : eraseV u = u := by simp [eraseV,u]
  rw [map_mul,hu] at he
  obtain ⟨k,hk⟩ := difference q
  rw [← hxy]
  apply totalIdeal.add_mem hx
  rw [show u*q = u*eraseV q + u*v*k by linear_combination u*hk]
  exact totalIdeal.add_mem he (Ideal.mul_mem_right _ _ genT.2.2.2)

private theorem ringGlue : gluing := by
  let f := (Ideal.Quotient.factor belowA).prod (Ideal.Quotient.factor belowB)
  have hf (p : Poly) : f (Ideal.Quotient.mk totalIdeal p) =
      (Ideal.Quotient.mk surfaceA p,Ideal.Quotient.mk surfaceB p) := by
    simp [f]
  refine ⟨f,hf,?_,?_⟩
  · intro x y he
    obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨q,rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [hf,hf,Prod.mk.injEq,Ideal.Quotient.eq,Ideal.Quotient.eq] at he
    exact Ideal.Quotient.eq.mpr (both he.1 he.2)
  · intro p q
    rw [Ideal.Quotient.eq,section_eq]
    constructor
    · rintro ⟨x,hx⟩
      obtain ⟨r,rfl⟩ := Ideal.Quotient.mk_surjective x
      rw [hf,Prod.mk.injEq,Ideal.Quotient.eq,Ideal.Quotient.eq] at hx
      exact Submodule.mem_sup.mpr ⟨p-r,by simpa using surfaceA.neg_mem hx.1,
        r-q,hx.2,by ring⟩
    · intro h
      obtain ⟨x,hx,y,hy,he⟩ := Submodule.mem_sup.mp h
      refine ⟨Ideal.Quotient.mk totalIdeal (p-x),?_⟩
      rw [hf,Prod.mk.injEq,Ideal.Quotient.eq,Ideal.Quotient.eq]
      constructor
      · simpa using surfaceA.neg_mem hx
      · rwa [show p-x-q = y by linear_combination -he]

private theorem stable_basis {x y : V} (h : frame x y)
    (hl : D x ∈ line x) (hp : D y ∈ plane x y) :
    D x = zeroV ∧ ∃ k, D y = sm k x := by
  obtain ⟨s,hs⟩ := hl
  have hx : D x = zeroV := by
    by_cases hs0 : s = 0
    · rw [hs,hs0]
      simp [sm,zeroV]
    simp [D,sm,hs0] at hs
    apply False.elim
    apply h.1
    cases x
    simp [zeroV] at *
    grind
  refine ⟨hx,?_⟩
  obtain ⟨a,b,he⟩ := hp
  by_cases hb : b = 0
  · exact ⟨a,by simpa [hb,lin,sm] using he⟩
  have hy : D y = zeroV := by
    simp [D,zeroV] at hx
    simp [lin,D,hx.1,hx.2.1,hx.2.2.1,hx.2.2.2,hb] at he
    simp [D,zeroV]
    grind
  exact ⟨0,by simp [hy,sm,zeroV]⟩

private theorem intrinsic (L P : Set V) : stableFlag L P ↔ fibre L P := by
  constructor
  · rintro ⟨⟨x,y,h,rfl,rfl⟩,hn,hl,hp⟩
    have hx := left_self x y
    have hy := right_self x y
    exact ⟨x,y,⟨h,by simpa [sqZero,sq] using (hn x hx x hx).1,
      by simpa [sqZero,sq] using (hn y hy y hy).1,hn x hx y hy,
      stable_basis h (hl x (line_self x)) (hp y hy)⟩,rfl,rfl⟩
  · rintro ⟨x,y,hs,rfl,rfl⟩
    have hd := hs.2.2.2.2.1
    obtain ⟨k,hk⟩ := hs.2.2.2.2.2
    refine ⟨⟨x,y,hs.1,rfl,rfl⟩,?_,?_,?_⟩
    · obtain ⟨m,n,a,r,A,h,l,⟨_,rfl,rfl,_⟩,hal⟩ := normal x y hs
      rintro _ ⟨s,t,rfl⟩ _ ⟨p,q,rfl⟩
      rcases mul_eq_zero.mp hal with h0|h0
      all_goals
        simp only [annihilate,lin,vec,h0]
        repeat' apply And.intro
        all_goals ring
    · rintro _ ⟨s,rfl⟩
      refine ⟨0,?_⟩
      have e : sm s x = lin s 0 x x := by simp [lin,sm]
      rw [e,exceptional.1.1,hd]
      simp [lin,sm,zeroV]
    · rintro _ ⟨s,t,rfl⟩
      refine ⟨t*k,0,?_⟩
      rw [exceptional.1.1,hd,hk]
      simp [lin,sm,zeroV,mul_assoc]

private theorem branches {m n a r b l : ℂ} (h : atlas m n a r b l) :
    (killed (flag m n a r b l).2 ↔ l = 0) ∧
    (lowerLine (flag m n a r b l).1 ↔ a = 0) := by
  simp only [flag]
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
  · intro he
    have hz := he _ (right_self _ _)
    simp [D,vec,zeroV] at hz
    rcases h.1 with hw|hw <;> grind
  · rintro rfl _ ⟨s,t,rfl⟩
    simp [D,lin,vec,zeroV]
  · intro he
    exact he _ (line_self _)
  · rintro rfl _ ⟨s,rfl⟩
    simp [sm,vec]

private theorem intersection (L P : Set V) :
    stableFlag L P ∧ killed P ∧ lowerLine L ↔
      ∃ m n, nz m n ∧ (L,P) = flag m n 0 1 1 0 := by
  rw [intrinsic,cover]
  constructor
  · rintro ⟨⟨m,n,a,r,b,l,h,he⟩,hp,hl⟩
    have hl' : lowerLine (flag m n a r b l).1 := by rwa [← he]
    have hp' : killed (flag m n a r b l).2 := by rwa [← he]
    have ha := (branches h).2.mp hl'
    have hz := (branches h).1.mp hp'
    subst a l
    have hr : r ≠ 0 := by simpa [nz] using h.2.1
    have hb : b ≠ 0 := by simpa [nz] using h.2.2.1
    exact ⟨m,n,h.1,he.trans (compatible ⟨1,one_ne_zero,by simp,by simp,
      ⟨r⁻¹,inv_ne_zero hr,by simp,by simp [hr]⟩,
      ⟨b⁻¹,inv_ne_zero hb,by simp [hb],by simp⟩⟩)⟩
  · rintro ⟨m,n,hw,he⟩
    have h : atlas m n 0 1 1 0 := ⟨hw,Or.inr one_ne_zero,Or.inl one_ne_zero,Or.inl rfl⟩
    refine ⟨⟨m,n,0,1,1,0,h,he⟩,?_,?_⟩
    · simpa only [← he] using (branches h).1.mpr rfl
    · simpa only [← he] using (branches h).2.mpr rfl

theorem OMA.solution : type_of% @OMA.S_mo_446398.main := by
  exact ⟨exceptional,intrinsic,fun L P => (intrinsic L P).trans (cover L P),
    fun _ _ _ _ _ _ _ _ _ _ _ _ h H => ⟨recover h H,compatible⟩,
    fun _ _ _ _ _ _ h => branches h,intersection,
    fun _ => ⟨forwardOpen,reverseOpen⟩,ringGlue⟩

end
