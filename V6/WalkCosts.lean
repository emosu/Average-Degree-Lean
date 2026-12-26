import V6.Uniform

/-!
Section 5.2 and Appendix A use the same quantities with different
denominators. This module checks their identities. Set t=1/m, so
1/(m-j)=t/(1-jt), k=m+1 and H=(1-s)(1+t).
-/
namespace V6.Uniform
noncomputable section
set_option maxHeartbeats 3600000

def fees (s t q r₁ r₂ : ℝ) :=
  let u := (1-s)*t
  let H := (1-s)*(1+t)
  let f := (1-2*u)*(1-3*u)
  let F₁ := 12*r₁*t/(1-2*t)+2*t/(1-4*t)
  let F₂ := 6*r₂*t/(1-t)+6*r₁*t/(1-2*t)
  f/(1-4*t) + (1-q)*(H*F₁+(s-3*u)*F₂)

def failureN (e : Bool) (s t q r₁ r₂ : ℝ) :=
  let u := (1-s)*t
  let H := (1-s)*(1+t)
  let r := s-2*u
  let ω := (1+t)/((1-t)*(1-2*t))
  let σ := (1+t)^2/(8*(1-2*t)^2)
  if e then r*fees s t q r₁ r₂+r*(1-q)*(2*H+3*(s-3*u))
  else (r*fees s t q r₁ r₂+ω*(1-2*u)*r)/(1-σ)

private theorem fees_eq (s t q r₁ r₂ : ℝ) (ht : t ≤ 1/12) :
    fN s t q r₁ r₂ = denN true t * fees s t q r₁ r₂ := by
  have hp : 0 < 1-t := by linarith
  have hq : 0 < 1-2*t := by linarith
  have hr : 0 < 1-4*t := by linarith
  have h₁ : denN true t * (12*r₁*t/(1-2*t)+2*t/(1-4*t)) =
      12*r₁*t*(1-t)*(1-4*t)+2*t*(1-t)*(1-2*t) := by
    simp only [denN,if_true]
    field_simp
    ring
  have h₂ : denN true t * (6*r₂*t/(1-t)+6*r₁*t/(1-2*t)) =
      6*r₂*t*(1-2*t)*(1-4*t)+6*r₁*t*(1-t)*(1-4*t) := by
    simp only [denN,if_true]
    field_simp
    ring
  have hf (f : ℝ) : denN true t * (f/(1-4*t)) = (1-t)*(1-2*t)*f := by
    simp only [denN,if_true]
    field_simp
    ring
  unfold fN fees
  dsimp only
  rw [mul_add (denN true t),hf,← h₁,← h₂]
  ring

theorem failureN_eq (e : Bool) (s t q r₁ r₂ : ℝ) (ht : t ≤ 1/12) :
    numN e s t q r₁ r₂ = denN e t * failureN e s t q r₁ r₂ := by
  have he := fees_eq s t q r₁ r₂ ht
  cases e
  · have hp : 0 < 1-t := by linarith
    have hq : 0 < 1-2*t := by linarith
    have hσ : 0 < 1-(1+t)^2/(8*(1-2*t)^2) := by
      rw [sub_pos,div_lt_iff₀ (by positivity)]
      linarith [sq_nonneg t]
    have hd : denN false t = 8*(1-2*t)*denN true t*(1-(1+t)^2/(8*(1-2*t)^2)) := by
      simp only [denN,Bool.false_eq_true,if_false,if_true]
      field_simp
      ring
    have hw : denN true t * ((1+t)/((1-t)*(1-2*t))) = (1+t)*(1-4*t) := by
      simp only [denN,if_true]
      field_simp
      ring
    simp only [numN,failureN,Bool.false_eq_true,if_false]
    rw [he,hd,mul_assoc (8*(1-2*t)*denN true t),mul_div_cancel₀ _ hσ.ne']
    rw [←hw]
    ring
  · simp only [numN,failureN,if_true]
    rw [he]
    ring

/-- X(q) from (eq:fcost), before clearing its denominators. -/
theorem X_expansion (m : ℕ) (s t q α : ℝ) (ht : t ≤ 1/12) :
    let u := (1-s)*t
    let r := s-2*u
    let A₂ := (α-11*u)*(1+r)+s*(β s-11*u)+α*u+2*(1+t)/(1-7*t)*s*u
    X m s t q α (T₂ (m-1)) =
      A₂*(1-q)+(2*(α-10*u)+1/4)*(s-q-u)+r*u+
        failureN (early m) s t q (T₁ (m-1)) (T₂ (m-1)) := by
  have hd := d_pos t ht
  have hn := den_pos (early m) t ht
  have h : exclN s t (β s) α = d t*((α-11*((1-s)*t))*(1+(s-2*((1-s)*t)))+
      s*(β s-11*((1-s)*t))+α*((1-s)*t)+2*(1+t)/(1-7*t)*s*((1-s)*t)) := by
    unfold exclN d
    unfold d at hd
    dsimp only
    field_simp
    ring
  dsimp only
  unfold X numX
  dsimp only
  rw [h,failureN_eq _ _ _ _ _ _ ht,div_eq_iff (mul_pos hd hn).ne']
  ring

def markFee (s t r₂ : ℝ) :=
  let u := (1-s)*t
  let H := (1-s)*(1+t)
  let f := (1-2*u)*(1-3*u)
  let F₁ := 12*t/(1-t)+2*t/(1-3*t)
  let F₂ := 6*r₂*t+6*t/(1-t)
  f/((1-3*t)*H) + H*F₁ + (s-3*u)*F₂ + (1+t)/(1-t)*(1-2*u)

def markN (s t r₂ : ℝ) :=
  let u := (1-s)*t
  let r := s-2*u
  r*markFee s t r₂ / (1-(1+2*t)^2/(8*(1-t)^2))

private theorem markIdentity (s t r₂ : ℝ) (hs : s ≤ 1/3)
    (ht : 0 < t) (hu : t ≤ 1/24) :
    let u := (1-s)*t
    let H := (1-s)*(1+t)
    let r := s-2*u
    let f := (1-2*u)*(1-3*u)
    (1-3*t)*H*markSigma t*markN s t r₂ =
      8*(1-t)*r*((1-t)*f+H^2*(12*t*(1-3*t)+2*t*(1-t))+
        H*(s-3*u)*(6*r₂*t*(1-t)+6*t)*(1-3*t)+(1+t)*(1-3*t)*H*(1-2*u)) := by
  have hp : 0 < 1-t := by linarith
  have hq : 0 < 1-3*t := by linarith
  have hH : 0 < (1-s)*(1+t) := mul_pos (by linarith) (by linarith)
  have hσ : 0 < 1-(1+2*t)^2/(8*(1-t)^2) := by
    rw [sub_pos,div_lt_iff₀ (by positivity)]
    linarith [sq_nonneg t]
  have he : markSigma t = 8*(1-t)^2*(1-(1+2*t)^2/(8*(1-t)^2)) := by
    unfold markSigma
    field_simp

  have h₁ : (1-t)*(1-3*t)*(12*t/(1-t)+2*t/(1-3*t)) =
      12*t*(1-3*t)+2*t*(1-t) := by field_simp
  have h₂ : (1-t)*(6*r₂*t+6*t/(1-t)) = 6*r₂*t*(1-t)+6*t := by field_simp
  have h₃ : (1-t)*((1+t)/(1-t)) = 1+t := mul_div_cancel₀ _ hp.ne'
  have h₄ (z : ℝ) : ((1-3*t)*((1-s)*(1+t))) * (z/((1-3*t)*((1-s)*(1+t)))) = z :=
    mul_div_cancel₀ _ (mul_pos hq hH).ne'
  dsimp only
  unfold markN markFee
  dsimp only
  rw [he,← mul_assoc _ (8*(1-t)^2),mul_assoc (_ * (8*(1-t)^2)),mul_div_cancel₀ _ hσ.ne']
  have hr (r H f w x y a : ℝ) (h : (1-3*t)*H*a = f) :
      (1-3*t)*H*(8*(1-t)^2)*(r*(a+H*w+(s-3*((1-s)*t))*x+y*(1-2*((1-s)*t)))) =
      8*(1-t)*r*((1-t)*f+H^2*((1-t)*(1-3*t)*w)+
        H*(s-3*((1-s)*t))*((1-t)*x)*(1-3*t)+((1-t)*y)*(1-3*t)*H*(1-2*((1-s)*t))) := by
    rw [←h]
    ring
  rw [hr _ _ _ _ _ _ _ (h₄ _),h₁,h₂,h₃]

/-- J_M from (eq:fcost), before clearing its denominators. -/
theorem JM_expansion (m : ℕ) (s t : ℝ) (hs : s ≤ 1/3)
    (ht : 0 < t) (hu : t ≤ 1/24) :
    let u := (1-s)*t
    let H := (1-s)*(1+t)
    let r := s-2*u
    let A₁ := (2/3-11*u)*(1+r)+s*(2/3-11*u)+2/3*u+2*(1+t)/(1-6*t)*s*u
    JM m s t = A₁ + r*u/H + markN s t (T₂ m) := by
  have hd : 0 < 1-6*t := by linarith
  have hq : 0 < 1-3*t := by linarith
  have hH : 0 < (1-s)*(1+t) := mul_pos (by linarith) (by linarith)
  have hσ : 0 < markSigma t := by unfold markSigma; linarith [sq_nonneg t]
  have hD : 0 < markDen s t := mul_pos (mul_pos (mul_pos hd hq) hH) hσ
  have hA : (1-6*t)*(2*(1+t)/(1-6*t)) = 2*(1+t) := mul_div_cancel₀ _ hd.ne'
  have hB (z : ℝ) : (1-s)*(1+t)*(z/((1-s)*(1+t))) = z :=
    mul_div_cancel₀ _ hH.ne'
  have h := markIdentity s t (T₂ m) hs ht hu
  dsimp only at h ⊢
  unfold JM
  rw [div_eq_iff hD.ne']
  unfold markNum markDen
  dsimp only
  rw [←h]
  linarith only [congrArg (fun z => z*s*((1-s)*t)*((1-s)*(1+t))*(1-3*t)*markSigma t) hA,
    congrArg (fun z => z*(1-6*t)*(1-3*t)*markSigma t) (hB ((s-2*((1-s)*t))*((1-s)*t)))]

end
end V6.Uniform
