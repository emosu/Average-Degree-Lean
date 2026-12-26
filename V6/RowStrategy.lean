import V6.RowRule

/-! A finite strategy for Lemma 3.1. The five digits of each state
are the names of e,a,b,c,d. The two missing pairs are 01 and 23.
New colors are named 4,5,... in order of appearance. Every transition
is an ordinary Lean term using the step rule. -/
namespace V6.Row
set_option linter.unusedVariables false
variable {V : Type} {D : ℕ}

private theorem win01021 (R : Rules V D) {k0 k1 k2 k3 : Fin D}
    (d01 : k0 ≠ k1) (d02 : k0 ≠ k2) (d03 : k0 ≠ k3) (d12 : k1 ≠ k2) (d13 : k1 ≠ k3) (d23 : k2 ≠ k3)
    (h : Bad V k0 k1 k0 k2 k1 k0 k1 k2 k3) : False := by
  exact R.win h rfl (.inl rfl) (.inr ⟨rfl,Or.inl rfl⟩)

private theorem win02021 (R : Rules V D) {k0 k1 k2 k3 : Fin D}
    (d01 : k0 ≠ k1) (d02 : k0 ≠ k2) (d03 : k0 ≠ k3) (d12 : k1 ≠ k2) (d13 : k1 ≠ k3) (d23 : k2 ≠ k3)
    (h : Bad V k0 k2 k0 k2 k1 k0 k1 k2 k3) : False := by
  exact R.win h rfl (.inl rfl) (.inl rfl)

private theorem win02024 (R : Rules V D) {k0 k1 k2 k3 k4 : Fin D}
    (d01 : k0 ≠ k1) (d02 : k0 ≠ k2) (d03 : k0 ≠ k3) (d04 : k0 ≠ k4) (d12 : k1 ≠ k2) (d13 : k1 ≠ k3) (d14 : k1 ≠ k4) (d23 : k2 ≠ k3) (d24 : k2 ≠ k4) (d34 : k3 ≠ k4)
    (h : Bad V k0 k2 k0 k2 k4 k0 k1 k2 k3) : False := by
  exact R.win h rfl (.inl rfl) (.inl rfl)

private theorem win04024 (R : Rules V D) {k0 k1 k2 k3 k4 : Fin D}
    (d01 : k0 ≠ k1) (d02 : k0 ≠ k2) (d03 : k0 ≠ k3) (d04 : k0 ≠ k4) (d12 : k1 ≠ k2) (d13 : k1 ≠ k3) (d14 : k1 ≠ k4) (d23 : k2 ≠ k3) (d24 : k2 ≠ k4) (d34 : k3 ≠ k4)
    (h : Bad V k0 k4 k0 k2 k4 k0 k1 k2 k3) : False := by
  exact R.win h rfl (.inl rfl) (.inr ⟨rfl,Or.inl rfl⟩)

private theorem win04041 (R : Rules V D) {k0 k1 k2 k3 k4 : Fin D}
    (d01 : k0 ≠ k1) (d02 : k0 ≠ k2) (d03 : k0 ≠ k3) (d04 : k0 ≠ k4) (d12 : k1 ≠ k2) (d13 : k1 ≠ k3) (d14 : k1 ≠ k4) (d23 : k2 ≠ k3) (d24 : k2 ≠ k4) (d34 : k3 ≠ k4)
    (h : Bad V k0 k4 k0 k4 k1 k0 k1 k2 k3) : False := by
  exact R.win h rfl (.inl rfl) (.inl rfl)

private theorem win04045 (R : Rules V D) {k0 k1 k2 k3 k4 k5 : Fin D}
    (d01 : k0 ≠ k1) (d02 : k0 ≠ k2) (d03 : k0 ≠ k3) (d04 : k0 ≠ k4) (d05 : k0 ≠ k5) (d12 : k1 ≠ k2) (d13 : k1 ≠ k3) (d14 : k1 ≠ k4) (d15 : k1 ≠ k5) (d23 : k2 ≠ k3) (d24 : k2 ≠ k4) (d25 : k2 ≠ k5) (d34 : k3 ≠ k4) (d35 : k3 ≠ k5) (d45 : k4 ≠ k5)
    (h : Bad V k0 k4 k0 k4 k5 k0 k1 k2 k3) : False := by
  exact R.win h rfl (.inl rfl) (.inl rfl)

private theorem win40420 (R : Rules V D) {k0 k1 k2 k3 k4 : Fin D}
    (d01 : k0 ≠ k1) (d02 : k0 ≠ k2) (d03 : k0 ≠ k3) (d04 : k0 ≠ k4) (d12 : k1 ≠ k2) (d13 : k1 ≠ k3) (d14 : k1 ≠ k4) (d23 : k2 ≠ k3) (d24 : k2 ≠ k4) (d34 : k3 ≠ k4)
    (h : Bad V k4 k0 k4 k2 k0 k0 k1 k2 k3) : False := by
  have z := R.play k0 h d04.symm (by simp)
  simp only [Equiv.swap_apply_left, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne d24 d02.symm] at z
  rcases z with ⟨g,hf⟩ | g
  · exact hf ⟨trivial,trivial⟩
  · exact win04024 R d01 d02 d03 d04 d12 d13 d14 d23 d24 d34 g

private theorem win02320 (R : Rules V D) {k0 k1 k2 k3 : Fin D}
    (d01 : k0 ≠ k1) (d02 : k0 ≠ k2) (d03 : k0 ≠ k3) (d12 : k1 ≠ k2) (d13 : k1 ≠ k3) (d23 : k2 ≠ k3)
    (h : Bad V k0 k2 k3 k2 k0 k0 k1 k2 k3) : False := by
  have z := R.play k3 h d03 (by simp)
  simp only [Equiv.swap_apply_left, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne d02.symm d23] at z
  rcases z with ⟨g,hf⟩ | g
  · exact win01021 R d23.symm d03.symm d13.symm d02.symm d12.symm d01 g.rev.flipT
  · exact g.legal.2.2.2.2.2.2.2.2 rfl

private theorem win04240 (R : Rules V D) {k0 k1 k2 k3 k4 : Fin D}
    (d01 : k0 ≠ k1) (d02 : k0 ≠ k2) (d03 : k0 ≠ k3) (d04 : k0 ≠ k4) (d12 : k1 ≠ k2) (d13 : k1 ≠ k3) (d14 : k1 ≠ k4) (d23 : k2 ≠ k3) (d24 : k2 ≠ k4) (d34 : k3 ≠ k4)
    (h : Bad V k0 k4 k2 k4 k0 k0 k1 k2 k3) : False := by
  have z := R.play k2 h d02 (by simp)
  simp only [Equiv.swap_apply_left, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne d04.symm d24.symm] at z
  rcases z with ⟨g,hf⟩ | g
  · exact win04024 R d23 d02.symm d12.symm d24 d03.symm d13.symm d34 d01 d04 d14 g.rev
  · exact g.legal.2.2.2.2.2.2.2.1 rfl

private theorem win40240 (R : Rules V D) {k0 k1 k2 k3 k4 : Fin D}
    (d01 : k0 ≠ k1) (d02 : k0 ≠ k2) (d03 : k0 ≠ k3) (d04 : k0 ≠ k4) (d12 : k1 ≠ k2) (d13 : k1 ≠ k3) (d14 : k1 ≠ k4) (d23 : k2 ≠ k3) (d24 : k2 ≠ k4) (d34 : k3 ≠ k4)
    (h : Bad V k4 k0 k2 k4 k0 k0 k1 k2 k3) : False := by
  have z := R.play k0 h d04.symm (by simp)
  simp only [Equiv.swap_apply_left, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne d24 d02.symm] at z
  rcases z with ⟨g,hf⟩ | g
  · exact win04240 R d01 d02 d03 d04 d12 d13 d14 d23 d24 d34 g
  · exact g.legal.2.2.2.2.2.1 rfl

private theorem win02120 (R : Rules V D) {k0 k1 k2 k3 : Fin D}
    (d01 : k0 ≠ k1) (d02 : k0 ≠ k2) (d03 : k0 ≠ k3) (d12 : k1 ≠ k2) (d13 : k1 ≠ k3) (d23 : k2 ≠ k3)
    (h : Bad V k0 k2 k1 k2 k0 k0 k1 k2 k3) : False := by
  have z := R.play k2 h d02 (by simp)
  simp only [Equiv.swap_apply_left, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne d01.symm d12] at z
  rcases z with ⟨g,hf⟩ | g
  · exact win02320 R d23 d02.symm d12.symm d03.symm d13.symm d01 g.rev
  · exact g.legal.2.2.2.2.2.1 rfl

private theorem win04124 (R : Rules V D) {k0 k1 k2 k3 k4 : Fin D}
    (d01 : k0 ≠ k1) (d02 : k0 ≠ k2) (d03 : k0 ≠ k3) (d04 : k0 ≠ k4) (d12 : k1 ≠ k2) (d13 : k1 ≠ k3) (d14 : k1 ≠ k4) (d23 : k2 ≠ k3) (d24 : k2 ≠ k4) (d34 : k3 ≠ k4)
    (h : Bad V k0 k4 k1 k2 k4 k0 k1 k2 k3) : False := by
  have z := R.play k2 h d02 (by simp)
  simp only [Equiv.swap_apply_left, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne d04.symm d24.symm, Equiv.swap_apply_of_ne_of_ne d01.symm d12] at z
  rcases z with ⟨g,hf⟩ | g
  · exact win04240 R d23 d12.symm d02.symm d24 d13.symm d03.symm d34 d01.symm d14 d04 g.rev.flipU
  · exact g.legal.2.2.2.2.2.1 rfl

private theorem win45025 (R : Rules V D) {k0 k1 k2 k3 k4 k5 : Fin D}
    (d01 : k0 ≠ k1) (d02 : k0 ≠ k2) (d03 : k0 ≠ k3) (d04 : k0 ≠ k4) (d05 : k0 ≠ k5) (d12 : k1 ≠ k2) (d13 : k1 ≠ k3) (d14 : k1 ≠ k4) (d15 : k1 ≠ k5) (d23 : k2 ≠ k3) (d24 : k2 ≠ k4) (d25 : k2 ≠ k5) (d34 : k3 ≠ k4) (d35 : k3 ≠ k5) (d45 : k4 ≠ k5)
    (h : Bad V k4 k5 k0 k2 k5 k0 k1 k2 k3) : False := by
  have z := R.play k1 h d14.symm (by simp)
  simp only [Equiv.swap_apply_left, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne d45.symm d15.symm, Equiv.swap_apply_of_ne_of_ne d04 d01, Equiv.swap_apply_of_ne_of_ne d24 d12.symm] at z
  rcases z with ⟨g,hf⟩ | g
  · exact win04124 R d01.symm d12 d13 d15 d02 d03 d05 d23 d25 d35 g.flipT
  · exact win04124 R d01.symm d12 d13 d15 d02 d03 d05 d23 d25 d35 g.flipT

private theorem win01231 (R : Rules V D) {k0 k1 k2 k3 : Fin D}
    (d01 : k0 ≠ k1) (d02 : k0 ≠ k2) (d03 : k0 ≠ k3) (d12 : k1 ≠ k2) (d13 : k1 ≠ k3) (d23 : k2 ≠ k3)
    (h : Bad V k0 k1 k2 k3 k1 k0 k1 k2 k3) : False := by
  have z := R.play k3 h d03 (by simp)
  simp only [Equiv.swap_apply_left, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne d01.symm d13, Equiv.swap_apply_of_ne_of_ne d02.symm d23] at z
  rcases z with ⟨g,hf⟩ | g
  · exact win02120 R d23.symm d13.symm d03.symm d12.symm d02.symm d01.symm g.rev.flipT.flipU
  · exact g.legal.2.2.2.2.2.1 rfl

private theorem win01241 (R : Rules V D) {k0 k1 k2 k3 k4 : Fin D}
    (d01 : k0 ≠ k1) (d02 : k0 ≠ k2) (d03 : k0 ≠ k3) (d04 : k0 ≠ k4) (d12 : k1 ≠ k2) (d13 : k1 ≠ k3) (d14 : k1 ≠ k4) (d23 : k2 ≠ k3) (d24 : k2 ≠ k4) (d34 : k3 ≠ k4)
    (h : Bad V k0 k1 k2 k4 k1 k0 k1 k2 k3) : False := by
  have z := R.play k4 h d04 (by simp)
  simp only [Equiv.swap_apply_left, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne d01.symm d14, Equiv.swap_apply_of_ne_of_ne d02.symm d24] at z
  rcases z with ⟨g,hf⟩ | g
  · exact win40240 R d01.symm d12 d13 d14 d02 d03 d04 d23 d24 d34 g.flipT
  · exact g.legal.2.2.2.2.2.1 rfl

private theorem win02420 (R : Rules V D) {k0 k1 k2 k3 k4 : Fin D}
    (d01 : k0 ≠ k1) (d02 : k0 ≠ k2) (d03 : k0 ≠ k3) (d04 : k0 ≠ k4) (d12 : k1 ≠ k2) (d13 : k1 ≠ k3) (d14 : k1 ≠ k4) (d23 : k2 ≠ k3) (d24 : k2 ≠ k4) (d34 : k3 ≠ k4)
    (h : Bad V k0 k2 k4 k2 k0 k0 k1 k2 k3) : False := by
  have z := R.play k4 h d04 (by simp)
  simp only [Equiv.swap_apply_left, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne d02.symm d24] at z
  rcases z with ⟨g,hf⟩ | g
  · exact win40420 R d23 d02.symm d12.symm d24 d03.symm d13.symm d34 d01 d04 d14 g.rev
  · exact win40240 R d23 d02.symm d12.symm d24 d03.symm d13.symm d34 d01 d04 d14 g.rev

private theorem win04241 (R : Rules V D) {k0 k1 k2 k3 k4 : Fin D}
    (d01 : k0 ≠ k1) (d02 : k0 ≠ k2) (d03 : k0 ≠ k3) (d04 : k0 ≠ k4) (d12 : k1 ≠ k2) (d13 : k1 ≠ k3) (d14 : k1 ≠ k4) (d23 : k2 ≠ k3) (d24 : k2 ≠ k4) (d34 : k3 ≠ k4)
    (h : Bad V k0 k4 k2 k4 k1 k0 k1 k2 k3) : False := by
  have z := R.play k3 h d03 (by simp)
  simp only [Equiv.swap_apply_left, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne d04.symm d34.symm, Equiv.swap_apply_of_ne_of_ne d02.symm d23, Equiv.swap_apply_of_ne_of_ne d01.symm d13] at z
  rcases z with ⟨g,hf⟩ | g
  · exact win04124 R d23.symm d13.symm d03.symm d34 d12.symm d02.symm d24 d01.symm d14 d04 g.rev.flipT.flipU
  · exact win04124 R d23.symm d13.symm d03.symm d34 d12.symm d02.symm d24 d01.symm d14 d04 g.rev.flipT.flipU

private theorem win40230 (R : Rules V D) {k0 k1 k2 k3 k4 : Fin D}
    (d01 : k0 ≠ k1) (d02 : k0 ≠ k2) (d03 : k0 ≠ k3) (d04 : k0 ≠ k4) (d12 : k1 ≠ k2) (d13 : k1 ≠ k3) (d14 : k1 ≠ k4) (d23 : k2 ≠ k3) (d24 : k2 ≠ k4) (d34 : k3 ≠ k4)
    (h : Bad V k4 k0 k2 k3 k0 k0 k1 k2 k3) : False := by
  have z := R.play k1 h d14.symm (by simp)
  simp only [Equiv.swap_apply_left, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne d04 d01, Equiv.swap_apply_of_ne_of_ne d24 d12.symm, Equiv.swap_apply_of_ne_of_ne d34 d13.symm] at z
  rcases z with ⟨g,hf⟩ | g
  · exact win01231 R d01.symm d12 d13 d02 d03 d23 g.flipT
  · exact win01231 R d01.symm d12 d13 d02 d03 d23 g.flipT

private theorem win40241 (R : Rules V D) {k0 k1 k2 k3 k4 : Fin D}
    (d01 : k0 ≠ k1) (d02 : k0 ≠ k2) (d03 : k0 ≠ k3) (d04 : k0 ≠ k4) (d12 : k1 ≠ k2) (d13 : k1 ≠ k3) (d14 : k1 ≠ k4) (d23 : k2 ≠ k3) (d24 : k2 ≠ k4) (d34 : k3 ≠ k4)
    (h : Bad V k4 k0 k2 k4 k1 k0 k1 k2 k3) : False := by
  have z := R.play k0 h d04.symm (by simp)
  simp only [Equiv.swap_apply_left, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne d24 d02.symm, Equiv.swap_apply_of_ne_of_ne d14 d01.symm] at z
  rcases z with ⟨g,hf⟩ | g
  · exact win04241 R d01 d02 d03 d04 d12 d13 d14 d23 d24 d34 g
  · exact g.legal.2.2.2.2.2.1 rfl

private theorem win40250 (R : Rules V D) {k0 k1 k2 k3 k4 k5 : Fin D}
    (d01 : k0 ≠ k1) (d02 : k0 ≠ k2) (d03 : k0 ≠ k3) (d04 : k0 ≠ k4) (d05 : k0 ≠ k5) (d12 : k1 ≠ k2) (d13 : k1 ≠ k3) (d14 : k1 ≠ k4) (d15 : k1 ≠ k5) (d23 : k2 ≠ k3) (d24 : k2 ≠ k4) (d25 : k2 ≠ k5) (d34 : k3 ≠ k4) (d35 : k3 ≠ k5) (d45 : k4 ≠ k5)
    (h : Bad V k4 k0 k2 k5 k0 k0 k1 k2 k3) : False := by
  have z := R.play k1 h d14.symm (by simp)
  simp only [Equiv.swap_apply_left, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne d04 d01, Equiv.swap_apply_of_ne_of_ne d24 d12.symm, Equiv.swap_apply_of_ne_of_ne d45.symm d15.symm] at z
  rcases z with ⟨g,hf⟩ | g
  · exact win01241 R d01.symm d12 d13 d15 d02 d03 d05 d23 d25 d35 g.flipT
  · exact win01241 R d01.symm d12 d13 d15 d02 d03 d05 d23 d25 d35 g.flipT

private theorem win01421 (R : Rules V D) {k0 k1 k2 k3 k4 : Fin D}
    (d01 : k0 ≠ k1) (d02 : k0 ≠ k2) (d03 : k0 ≠ k3) (d04 : k0 ≠ k4) (d12 : k1 ≠ k2) (d13 : k1 ≠ k3) (d14 : k1 ≠ k4) (d23 : k2 ≠ k3) (d24 : k2 ≠ k4) (d34 : k3 ≠ k4)
    (h : Bad V k0 k1 k4 k2 k1 k0 k1 k2 k3) : False := by
  have z := R.play k2 h d02 (by simp)
  simp only [Equiv.swap_apply_left, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne d01.symm d12, Equiv.swap_apply_of_ne_of_ne d04.symm d24.symm] at z
  rcases z with ⟨g,hf⟩ | g
  · exact win02420 R d23 d12.symm d02.symm d24 d13.symm d03.symm d34 d01.symm d14 d04 g.rev.flipU
  · exact g.legal.2.2.2.2.2.1 rfl

private theorem win02124 (R : Rules V D) {k0 k1 k2 k3 k4 : Fin D}
    (d01 : k0 ≠ k1) (d02 : k0 ≠ k2) (d03 : k0 ≠ k3) (d04 : k0 ≠ k4) (d12 : k1 ≠ k2) (d13 : k1 ≠ k3) (d14 : k1 ≠ k4) (d23 : k2 ≠ k3) (d24 : k2 ≠ k4) (d34 : k3 ≠ k4)
    (h : Bad V k0 k2 k1 k2 k4 k0 k1 k2 k3) : False := by
  have z := R.play k3 h d03 (by simp)
  simp only [Equiv.swap_apply_left, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne d02.symm d23, Equiv.swap_apply_of_ne_of_ne d01.symm d13, Equiv.swap_apply_of_ne_of_ne d04.symm d34.symm] at z
  rcases z with ⟨g,hf⟩ | g
  · exact win01241 R d23.symm d13.symm d03.symm d34 d12.symm d02.symm d24 d01.symm d14 d04 g.rev.flipT.flipU
  · exact win01241 R d23.symm d13.symm d03.symm d34 d12.symm d02.symm d24 d01.symm d14 d04 g.rev.flipT.flipU

private theorem win02321 (R : Rules V D) {k0 k1 k2 k3 : Fin D}
    (d01 : k0 ≠ k1) (d02 : k0 ≠ k2) (d03 : k0 ≠ k3) (d12 : k1 ≠ k2) (d13 : k1 ≠ k3) (d23 : k2 ≠ k3)
    (h : Bad V k0 k2 k3 k2 k1 k0 k1 k2 k3) : False := by
  have z := R.play k3 h d03 (by simp)
  simp only [Equiv.swap_apply_left, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne d02.symm d23, Equiv.swap_apply_of_ne_of_ne d01.symm d13] at z
  rcases z with ⟨g,hf⟩ | g
  · exact win01021 R d23.symm d13.symm d03.symm d12.symm d02.symm d01.symm g.rev.flipT.flipU
  · exact win01231 R d23.symm d03.symm d13.symm d02.symm d12.symm d01 g.rev.flipT

private theorem win04234 (R : Rules V D) {k0 k1 k2 k3 k4 : Fin D}
    (d01 : k0 ≠ k1) (d02 : k0 ≠ k2) (d03 : k0 ≠ k3) (d04 : k0 ≠ k4) (d12 : k1 ≠ k2) (d13 : k1 ≠ k3) (d14 : k1 ≠ k4) (d23 : k2 ≠ k3) (d24 : k2 ≠ k4) (d34 : k3 ≠ k4)
    (h : Bad V k0 k4 k2 k3 k4 k0 k1 k2 k3) : False := by
  have z := R.play k2 h d02 (by simp)
  simp only [Equiv.swap_apply_left, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne d04.symm d24.symm, Equiv.swap_apply_of_ne_of_ne d03.symm d23.symm] at z
  rcases z with ⟨g,hf⟩ | g
  · exact win04041 R d23 d02.symm d12.symm d24 d03.symm d13.symm d34 d01 d04 d14 g.rev
  · exact win04241 R d23 d02.symm d12.symm d24 d03.symm d13.symm d34 d01 d04 d14 g.rev

private theorem win40120 (R : Rules V D) {k0 k1 k2 k3 k4 : Fin D}
    (d01 : k0 ≠ k1) (d02 : k0 ≠ k2) (d03 : k0 ≠ k3) (d04 : k0 ≠ k4) (d12 : k1 ≠ k2) (d13 : k1 ≠ k3) (d14 : k1 ≠ k4) (d23 : k2 ≠ k3) (d24 : k2 ≠ k4) (d34 : k3 ≠ k4)
    (h : Bad V k4 k0 k1 k2 k0 k0 k1 k2 k3) : False := by
  have z := R.play k3 h d34.symm (by simp)
  simp only [Equiv.swap_apply_left, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne d04 d03, Equiv.swap_apply_of_ne_of_ne d14 d13, Equiv.swap_apply_of_ne_of_ne d24 d23] at z
  rcases z with ⟨g,hf⟩ | g
  · exact win02321 R d23.symm d03.symm d13.symm d02.symm d12.symm d01 g.rev.flipT
  · exact win02321 R d23.symm d03.symm d13.symm d02.symm d12.symm d01 g.rev.flipT

private theorem win40520 (R : Rules V D) {k0 k1 k2 k3 k4 k5 : Fin D}
    (d01 : k0 ≠ k1) (d02 : k0 ≠ k2) (d03 : k0 ≠ k3) (d04 : k0 ≠ k4) (d05 : k0 ≠ k5) (d12 : k1 ≠ k2) (d13 : k1 ≠ k3) (d14 : k1 ≠ k4) (d15 : k1 ≠ k5) (d23 : k2 ≠ k3) (d24 : k2 ≠ k4) (d25 : k2 ≠ k5) (d34 : k3 ≠ k4) (d35 : k3 ≠ k5) (d45 : k4 ≠ k5)
    (h : Bad V k4 k0 k5 k2 k0 k0 k1 k2 k3) : False := by
  have z := R.play k1 h d14.symm (by simp)
  simp only [Equiv.swap_apply_left, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne d04 d01, Equiv.swap_apply_of_ne_of_ne d45.symm d15.symm, Equiv.swap_apply_of_ne_of_ne d24 d12.symm] at z
  rcases z with ⟨g,hf⟩ | g
  · exact win01421 R d01.symm d12 d13 d15 d02 d03 d05 d23 d25 d35 g.flipT
  · exact win01421 R d01.symm d12 d13 d15 d02 d03 d05 d23 d25 d35 g.flipT

private theorem win45051 (R : Rules V D) {k0 k1 k2 k3 k4 k5 : Fin D}
    (d01 : k0 ≠ k1) (d02 : k0 ≠ k2) (d03 : k0 ≠ k3) (d04 : k0 ≠ k4) (d05 : k0 ≠ k5) (d12 : k1 ≠ k2) (d13 : k1 ≠ k3) (d14 : k1 ≠ k4) (d15 : k1 ≠ k5) (d23 : k2 ≠ k3) (d24 : k2 ≠ k4) (d25 : k2 ≠ k5) (d34 : k3 ≠ k4) (d35 : k3 ≠ k5) (d45 : k4 ≠ k5)
    (h : Bad V k4 k5 k0 k5 k1 k0 k1 k2 k3) : False := by
  have z := R.play k2 h d24.symm (by simp)
  simp only [Equiv.swap_apply_left, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne d45.symm d25.symm, Equiv.swap_apply_of_ne_of_ne d04 d02, Equiv.swap_apply_of_ne_of_ne d14 d12] at z
  rcases z with ⟨g,hf⟩ | g
  · exact win04234 R d23 d02.symm d12.symm d25 d03.symm d13.symm d35 d01 d05 d15 g.rev
  · exact win04234 R d23 d02.symm d12.symm d25 d03.symm d13.symm d35 d01 d05 d15 g.rev

private theorem win01240 (R : Rules V D) {k0 k1 k2 k3 k4 : Fin D}
    (d01 : k0 ≠ k1) (d02 : k0 ≠ k2) (d03 : k0 ≠ k3) (d04 : k0 ≠ k4) (d12 : k1 ≠ k2) (d13 : k1 ≠ k3) (d14 : k1 ≠ k4) (d23 : k2 ≠ k3) (d24 : k2 ≠ k4) (d34 : k3 ≠ k4)
    (h : Bad V k0 k1 k2 k4 k0 k0 k1 k2 k3) : False := by
  have z := R.play k4 h d04 (by simp)
  simp only [Equiv.swap_apply_left, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne d01.symm d14, Equiv.swap_apply_of_ne_of_ne d02.symm d24] at z
  rcases z with ⟨g,hf⟩ | g
  · exact win40241 R d01.symm d12 d13 d14 d02 d03 d04 d23 d24 d34 g.flipT
  · exact g.legal.2.2.2.2.2.1 rfl

private theorem win02130 (R : Rules V D) {k0 k1 k2 k3 : Fin D}
    (d01 : k0 ≠ k1) (d02 : k0 ≠ k2) (d03 : k0 ≠ k3) (d12 : k1 ≠ k2) (d13 : k1 ≠ k3) (d23 : k2 ≠ k3)
    (h : Bad V k0 k2 k1 k3 k0 k0 k1 k2 k3) : False := by
  have z := R.play k2 h d02 (by simp)
  simp only [Equiv.swap_apply_left, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne d01.symm d12, Equiv.swap_apply_of_ne_of_ne d03.symm d23.symm] at z
  rcases z with ⟨g,hf⟩ | g
  · exact win02321 R d23 d02.symm d12.symm d03.symm d13.symm d01 g.rev
  · exact g.legal.2.2.2.2.2.2.2.1 rfl

private theorem win02340 (R : Rules V D) {k0 k1 k2 k3 k4 : Fin D}
    (d01 : k0 ≠ k1) (d02 : k0 ≠ k2) (d03 : k0 ≠ k3) (d04 : k0 ≠ k4) (d12 : k1 ≠ k2) (d13 : k1 ≠ k3) (d14 : k1 ≠ k4) (d23 : k2 ≠ k3) (d24 : k2 ≠ k4) (d34 : k3 ≠ k4)
    (h : Bad V k0 k2 k3 k4 k0 k0 k1 k2 k3) : False := by
  have z := R.play k2 h d02 (by simp)
  simp only [Equiv.swap_apply_left, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne d03.symm d23.symm, Equiv.swap_apply_of_ne_of_ne d04.symm d24.symm] at z
  rcases z with ⟨g,hf⟩ | g
  · exact win02124 R d23 d02.symm d12.symm d24 d03.symm d13.symm d34 d01 d04 d14 g.rev
  · exact g.legal.2.2.2.2.2.2.2.1 rfl

private theorem win02421 (R : Rules V D) {k0 k1 k2 k3 k4 : Fin D}
    (d01 : k0 ≠ k1) (d02 : k0 ≠ k2) (d03 : k0 ≠ k3) (d04 : k0 ≠ k4) (d12 : k1 ≠ k2) (d13 : k1 ≠ k3) (d14 : k1 ≠ k4) (d23 : k2 ≠ k3) (d24 : k2 ≠ k4) (d34 : k3 ≠ k4)
    (h : Bad V k0 k2 k4 k2 k1 k0 k1 k2 k3) : False := by
  have z := R.play k3 h d03 (by simp)
  simp only [Equiv.swap_apply_left, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne d02.symm d23, Equiv.swap_apply_of_ne_of_ne d04.symm d34.symm, Equiv.swap_apply_of_ne_of_ne d01.symm d13] at z
  rcases z with ⟨g,hf⟩ | g
  · exact win01421 R d23.symm d13.symm d03.symm d34 d12.symm d02.symm d24 d01.symm d14 d04 g.rev.flipT.flipU
  · exact win01421 R d23.symm d13.symm d03.symm d34 d12.symm d02.symm d24 d01.symm d14 d04 g.rev.flipT.flipU

private theorem win04140 (R : Rules V D) {k0 k1 k2 k3 k4 : Fin D}
    (d01 : k0 ≠ k1) (d02 : k0 ≠ k2) (d03 : k0 ≠ k3) (d04 : k0 ≠ k4) (d12 : k1 ≠ k2) (d13 : k1 ≠ k3) (d14 : k1 ≠ k4) (d23 : k2 ≠ k3) (d24 : k2 ≠ k4) (d34 : k3 ≠ k4)
    (h : Bad V k0 k4 k1 k4 k0 k0 k1 k2 k3) : False := by
  have z := R.play k2 h d02 (by simp)
  simp only [Equiv.swap_apply_left, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne d04.symm d24.symm, Equiv.swap_apply_of_ne_of_ne d01.symm d12] at z
  rcases z with ⟨g,hf⟩ | g
  · exact win04234 R d23 d12.symm d02.symm d24 d13.symm d03.symm d34 d01.symm d14 d04 g.rev.flipU
  · exact g.legal.2.2.2.2.2.2.2.1 rfl

private theorem win40124 (R : Rules V D) {k0 k1 k2 k3 k4 : Fin D}
    (d01 : k0 ≠ k1) (d02 : k0 ≠ k2) (d03 : k0 ≠ k3) (d04 : k0 ≠ k4) (d12 : k1 ≠ k2) (d13 : k1 ≠ k3) (d14 : k1 ≠ k4) (d23 : k2 ≠ k3) (d24 : k2 ≠ k4) (d34 : k3 ≠ k4)
    (h : Bad V k4 k0 k1 k2 k4 k0 k1 k2 k3) : False := by
  have z := R.play k2 h d24.symm (by simp)
  simp only [Equiv.swap_apply_left, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne d04 d02, Equiv.swap_apply_of_ne_of_ne d14 d12] at z
  rcases z with ⟨g,hf⟩ | g
  · exact win02340 R d23 d02.symm d12.symm d24 d03.symm d13.symm d34 d01 d04 d14 g.rev
  · exact g.legal.2.2.2.2.2.2.2.1 rfl

private theorem win40140 (R : Rules V D) {k0 k1 k2 k3 k4 : Fin D}
    (d01 : k0 ≠ k1) (d02 : k0 ≠ k2) (d03 : k0 ≠ k3) (d04 : k0 ≠ k4) (d12 : k1 ≠ k2) (d13 : k1 ≠ k3) (d14 : k1 ≠ k4) (d23 : k2 ≠ k3) (d24 : k2 ≠ k4) (d34 : k3 ≠ k4)
    (h : Bad V k4 k0 k1 k4 k0 k0 k1 k2 k3) : False := by
  have z := R.play k0 h d04.symm (by simp)
  simp only [Equiv.swap_apply_left, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne d14 d01.symm] at z
  rcases z with ⟨g,hf⟩ | g
  · exact win04140 R d01 d02 d03 d04 d12 d13 d14 d23 d24 d34 g
  · exact g.legal.2.2.2.2.2.1 rfl

private theorem win01024 (R : Rules V D) {k0 k1 k2 k3 k4 : Fin D}
    (d01 : k0 ≠ k1) (d02 : k0 ≠ k2) (d03 : k0 ≠ k3) (d04 : k0 ≠ k4) (d12 : k1 ≠ k2) (d13 : k1 ≠ k3) (d14 : k1 ≠ k4) (d23 : k2 ≠ k3) (d24 : k2 ≠ k4) (d34 : k3 ≠ k4)
    (h : Bad V k0 k1 k0 k2 k4 k0 k1 k2 k3) : False := by
  have z := R.play k2 h d02 (by simp)
  simp only [Equiv.swap_apply_left, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne d01.symm d12, Equiv.swap_apply_of_ne_of_ne d04.symm d24.symm] at z
  rcases z with ⟨g,hf⟩ | g
  · exact win02340 R d23 d12.symm d02.symm d24 d13.symm d03.symm d34 d01.symm d14 d04 g.rev.flipU
  · exact g.legal.2.2.2.2.2.1 rfl

private theorem win01230 (R : Rules V D) {k0 k1 k2 k3 : Fin D}
    (d01 : k0 ≠ k1) (d02 : k0 ≠ k2) (d03 : k0 ≠ k3) (d12 : k1 ≠ k2) (d13 : k1 ≠ k3) (d23 : k2 ≠ k3)
    (h : Bad V k0 k1 k2 k3 k0 k0 k1 k2 k3) : False := by
  have z := R.play k3 h d03 (by simp)
  simp only [Equiv.swap_apply_left, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne d01.symm d13, Equiv.swap_apply_of_ne_of_ne d02.symm d23] at z
  rcases z with ⟨g,hf⟩ | g
  · exact win02130 R d23.symm d13.symm d03.symm d12.symm d02.symm d01.symm g.rev.flipT.flipU
  · exact g.legal.2.2.2.2.2.1 rfl

private theorem win02034 (R : Rules V D) {k0 k1 k2 k3 k4 : Fin D}
    (d01 : k0 ≠ k1) (d02 : k0 ≠ k2) (d03 : k0 ≠ k3) (d04 : k0 ≠ k4) (d12 : k1 ≠ k2) (d13 : k1 ≠ k3) (d14 : k1 ≠ k4) (d23 : k2 ≠ k3) (d24 : k2 ≠ k4) (d34 : k3 ≠ k4)
    (h : Bad V k0 k2 k0 k3 k4 k0 k1 k2 k3) : False := by
  have z := R.play k3 h d03 (by simp)
  simp only [Equiv.swap_apply_left, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne d02.symm d23, Equiv.swap_apply_of_ne_of_ne d04.symm d34.symm] at z
  rcases z with ⟨g,hf⟩ | g
  · exact win01240 R d23.symm d03.symm d13.symm d34 d02.symm d12.symm d24 d01 d04 d14 g.rev.flipT
  · exact g.legal.2.2.2.2.2.1 rfl

private theorem win02134 (R : Rules V D) {k0 k1 k2 k3 k4 : Fin D}
    (d01 : k0 ≠ k1) (d02 : k0 ≠ k2) (d03 : k0 ≠ k3) (d04 : k0 ≠ k4) (d12 : k1 ≠ k2) (d13 : k1 ≠ k3) (d14 : k1 ≠ k4) (d23 : k2 ≠ k3) (d24 : k2 ≠ k4) (d34 : k3 ≠ k4)
    (h : Bad V k0 k2 k1 k3 k4 k0 k1 k2 k3) : False := by
  have z := R.play k3 h d03 (by simp)
  simp only [Equiv.swap_apply_left, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne d02.symm d23, Equiv.swap_apply_of_ne_of_ne d01.symm d13, Equiv.swap_apply_of_ne_of_ne d04.symm d34.symm] at z
  rcases z with ⟨g,hf⟩ | g
  · exact win01240 R d23.symm d13.symm d03.symm d34 d12.symm d02.symm d24 d01.symm d14 d04 g.rev.flipT.flipU
  · exact g.legal.2.2.2.2.2.1 rfl

private theorem win02430 (R : Rules V D) {k0 k1 k2 k3 k4 : Fin D}
    (d01 : k0 ≠ k1) (d02 : k0 ≠ k2) (d03 : k0 ≠ k3) (d04 : k0 ≠ k4) (d12 : k1 ≠ k2) (d13 : k1 ≠ k3) (d14 : k1 ≠ k4) (d23 : k2 ≠ k3) (d24 : k2 ≠ k4) (d34 : k3 ≠ k4)
    (h : Bad V k0 k2 k4 k3 k0 k0 k1 k2 k3) : False := by
  have z := R.play k2 h d02 (by simp)
  simp only [Equiv.swap_apply_left, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne d04.symm d24.symm, Equiv.swap_apply_of_ne_of_ne d03.symm d23.symm] at z
  rcases z with ⟨g,hf⟩ | g
  · exact win02421 R d23 d02.symm d12.symm d24 d03.symm d13.symm d34 d01 d04 d14 g.rev
  · exact g.legal.2.2.2.2.2.2.2.1 rfl

private theorem win40231 (R : Rules V D) {k0 k1 k2 k3 k4 : Fin D}
    (d01 : k0 ≠ k1) (d02 : k0 ≠ k2) (d03 : k0 ≠ k3) (d04 : k0 ≠ k4) (d12 : k1 ≠ k2) (d13 : k1 ≠ k3) (d14 : k1 ≠ k4) (d23 : k2 ≠ k3) (d24 : k2 ≠ k4) (d34 : k3 ≠ k4)
    (h : Bad V k4 k0 k2 k3 k1 k0 k1 k2 k3) : False := by
  have z := R.play k3 h d34.symm (by simp)
  simp only [Equiv.swap_apply_left, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne d04 d03, Equiv.swap_apply_of_ne_of_ne d24 d23, Equiv.swap_apply_of_ne_of_ne d14 d13] at z
  rcases z with ⟨g,hf⟩ | g
  · exact win02130 R d23.symm d03.symm d13.symm d02.symm d12.symm d01 g.rev.flipT
  · exact win02134 R d23.symm d03.symm d13.symm d34 d02.symm d12.symm d24 d01 d04 d14 g.rev.flipT

private theorem win40251 (R : Rules V D) {k0 k1 k2 k3 k4 k5 : Fin D}
    (d01 : k0 ≠ k1) (d02 : k0 ≠ k2) (d03 : k0 ≠ k3) (d04 : k0 ≠ k4) (d05 : k0 ≠ k5) (d12 : k1 ≠ k2) (d13 : k1 ≠ k3) (d14 : k1 ≠ k4) (d15 : k1 ≠ k5) (d23 : k2 ≠ k3) (d24 : k2 ≠ k4) (d25 : k2 ≠ k5) (d34 : k3 ≠ k4) (d35 : k3 ≠ k5) (d45 : k4 ≠ k5)
    (h : Bad V k4 k0 k2 k5 k1 k0 k1 k2 k3) : False := by
  have z := R.play k3 h d34.symm (by simp)
  simp only [Equiv.swap_apply_left, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne d04 d03, Equiv.swap_apply_of_ne_of_ne d24 d23, Equiv.swap_apply_of_ne_of_ne d45.symm d35.symm, Equiv.swap_apply_of_ne_of_ne d14 d13] at z
  rcases z with ⟨g,hf⟩ | g
  · exact win02134 R d23.symm d03.symm d13.symm d35 d02.symm d12.symm d25 d01 d05 d15 g.rev.flipT
  · exact win02134 R d23.symm d03.symm d13.symm d35 d02.symm d12.symm d25 d01 d05 d15 g.rev.flipT

private theorem win40421 (R : Rules V D) {k0 k1 k2 k3 k4 : Fin D}
    (d01 : k0 ≠ k1) (d02 : k0 ≠ k2) (d03 : k0 ≠ k3) (d04 : k0 ≠ k4) (d12 : k1 ≠ k2) (d13 : k1 ≠ k3) (d14 : k1 ≠ k4) (d23 : k2 ≠ k3) (d24 : k2 ≠ k4) (d34 : k3 ≠ k4)
    (h : Bad V k4 k0 k4 k2 k1 k0 k1 k2 k3) : False := by
  have z := R.play k2 h d24.symm (by simp)
  simp only [Equiv.swap_apply_left, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne d04 d02, Equiv.swap_apply_of_ne_of_ne d14 d12] at z
  rcases z with ⟨g,hf⟩ | g
  · exact win02430 R d23 d02.symm d12.symm d24 d03.symm d13.symm d34 d01 d04 d14 g.rev
  · exact win02034 R d23 d02.symm d12.symm d24 d03.symm d13.symm d34 d01 d04 d14 g.rev

private theorem win01041 (R : Rules V D) {k0 k1 k2 k3 k4 : Fin D}
    (d01 : k0 ≠ k1) (d02 : k0 ≠ k2) (d03 : k0 ≠ k3) (d04 : k0 ≠ k4) (d12 : k1 ≠ k2) (d13 : k1 ≠ k3) (d14 : k1 ≠ k4) (d23 : k2 ≠ k3) (d24 : k2 ≠ k4) (d34 : k3 ≠ k4)
    (h : Bad V k0 k1 k0 k4 k1 k0 k1 k2 k3) : False := by
  have z := R.play k4 h d04 (by simp)
  simp only [Equiv.swap_apply_left, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne d01.symm d14] at z
  rcases z with ⟨g,hf⟩ | g
  · exact win40140 R d01.symm d12 d13 d14 d02 d03 d04 d23 d24 d34 g.flipT
  · exact g.legal.2.2.2.2.2.1 rfl

private theorem win01420 (R : Rules V D) {k0 k1 k2 k3 k4 : Fin D}
    (d01 : k0 ≠ k1) (d02 : k0 ≠ k2) (d03 : k0 ≠ k3) (d04 : k0 ≠ k4) (d12 : k1 ≠ k2) (d13 : k1 ≠ k3) (d14 : k1 ≠ k4) (d23 : k2 ≠ k3) (d24 : k2 ≠ k4) (d34 : k3 ≠ k4)
    (h : Bad V k0 k1 k4 k2 k0 k0 k1 k2 k3) : False := by
  have z := R.play k2 h d02 (by simp)
  simp only [Equiv.swap_apply_left, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne d01.symm d12, Equiv.swap_apply_of_ne_of_ne d04.symm d24.symm] at z
  rcases z with ⟨g,hf⟩ | g
  · exact win02430 R d23 d12.symm d02.symm d24 d13.symm d03.symm d34 d01.symm d14 d04 g.rev.flipU
  · exact g.legal.2.2.2.2.2.1 rfl

private theorem win02031 (R : Rules V D) {k0 k1 k2 k3 : Fin D}
    (d01 : k0 ≠ k1) (d02 : k0 ≠ k2) (d03 : k0 ≠ k3) (d12 : k1 ≠ k2) (d13 : k1 ≠ k3) (d23 : k2 ≠ k3)
    (h : Bad V k0 k2 k0 k3 k1 k0 k1 k2 k3) : False := by
  have z := R.play k3 h d03 (by simp)
  simp only [Equiv.swap_apply_left, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne d02.symm d23, Equiv.swap_apply_of_ne_of_ne d01.symm d13] at z
  rcases z with ⟨g,hf⟩ | g
  · exact win01230 R d23.symm d03.symm d13.symm d02.symm d12.symm d01 g.rev.flipT
  · exact g.legal.2.2.2.2.2.1 rfl

private theorem win02041 (R : Rules V D) {k0 k1 k2 k3 k4 : Fin D}
    (d01 : k0 ≠ k1) (d02 : k0 ≠ k2) (d03 : k0 ≠ k3) (d04 : k0 ≠ k4) (d12 : k1 ≠ k2) (d13 : k1 ≠ k3) (d14 : k1 ≠ k4) (d23 : k2 ≠ k3) (d24 : k2 ≠ k4) (d34 : k3 ≠ k4)
    (h : Bad V k0 k2 k0 k4 k1 k0 k1 k2 k3) : False := by
  have z := R.play k2 h d02 (by simp)
  simp only [Equiv.swap_apply_left, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne d04.symm d24.symm, Equiv.swap_apply_of_ne_of_ne d01.symm d12] at z
  rcases z with ⟨g,hf⟩ | g
  · exact hf ⟨trivial,trivial⟩
  · exact win02034 R d23 d02.symm d12.symm d24 d03.symm d13.symm d34 d01 d04 d14 g.rev

private theorem win02324 (R : Rules V D) {k0 k1 k2 k3 k4 : Fin D}
    (d01 : k0 ≠ k1) (d02 : k0 ≠ k2) (d03 : k0 ≠ k3) (d04 : k0 ≠ k4) (d12 : k1 ≠ k2) (d13 : k1 ≠ k3) (d14 : k1 ≠ k4) (d23 : k2 ≠ k3) (d24 : k2 ≠ k4) (d34 : k3 ≠ k4)
    (h : Bad V k0 k2 k3 k2 k4 k0 k1 k2 k3) : False := by
  have z := R.play k4 h d04 (by simp)
  simp only [Equiv.swap_apply_left, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne d02.symm d24, Equiv.swap_apply_of_ne_of_ne d03.symm d34] at z
  rcases z with ⟨g,hf⟩ | g
  · exact win40140 R d23 d02.symm d12.symm d24 d03.symm d13.symm d34 d01 d04 d14 g.rev
  · exact win40120 R d23 d02.symm d12.symm d24 d03.symm d13.symm d34 d01 d04 d14 g.rev

private theorem win02341 (R : Rules V D) {k0 k1 k2 k3 k4 : Fin D}
    (d01 : k0 ≠ k1) (d02 : k0 ≠ k2) (d03 : k0 ≠ k3) (d04 : k0 ≠ k4) (d12 : k1 ≠ k2) (d13 : k1 ≠ k3) (d14 : k1 ≠ k4) (d23 : k2 ≠ k3) (d24 : k2 ≠ k4) (d34 : k3 ≠ k4)
    (h : Bad V k0 k2 k3 k4 k1 k0 k1 k2 k3) : False := by
  have z := R.play k2 h d02 (by simp)
  simp only [Equiv.swap_apply_left, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne d03.symm d23.symm, Equiv.swap_apply_of_ne_of_ne d04.symm d24.symm, Equiv.swap_apply_of_ne_of_ne d01.symm d12] at z
  rcases z with ⟨g,hf⟩ | g
  · exact win02134 R d23 d02.symm d12.symm d24 d03.symm d13.symm d34 d01 d04 d14 g.rev
  · exact win02134 R d23 d02.symm d12.symm d24 d03.symm d13.symm d34 d01 d04 d14 g.rev

private theorem win04120 (R : Rules V D) {k0 k1 k2 k3 k4 : Fin D}
    (d01 : k0 ≠ k1) (d02 : k0 ≠ k2) (d03 : k0 ≠ k3) (d04 : k0 ≠ k4) (d12 : k1 ≠ k2) (d13 : k1 ≠ k3) (d14 : k1 ≠ k4) (d23 : k2 ≠ k3) (d24 : k2 ≠ k4) (d34 : k3 ≠ k4)
    (h : Bad V k0 k4 k1 k2 k0 k0 k1 k2 k3) : False := by
  have z := R.play k4 h d04 (by simp)
  simp only [Equiv.swap_apply_left, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne d01.symm d14, Equiv.swap_apply_of_ne_of_ne d02.symm d24] at z
  rcases z with ⟨g,hf⟩ | g
  · exact win40120 R d01 d02 d03 d04 d12 d13 d14 d23 d24 d34 g
  · exact win40124 R d01 d02 d03 d04 d12 d13 d14 d23 d24 d34 g

private theorem win40125 (R : Rules V D) {k0 k1 k2 k3 k4 k5 : Fin D}
    (d01 : k0 ≠ k1) (d02 : k0 ≠ k2) (d03 : k0 ≠ k3) (d04 : k0 ≠ k4) (d05 : k0 ≠ k5) (d12 : k1 ≠ k2) (d13 : k1 ≠ k3) (d14 : k1 ≠ k4) (d15 : k1 ≠ k5) (d23 : k2 ≠ k3) (d24 : k2 ≠ k4) (d25 : k2 ≠ k5) (d34 : k3 ≠ k4) (d35 : k3 ≠ k5) (d45 : k4 ≠ k5)
    (h : Bad V k4 k0 k1 k2 k5 k0 k1 k2 k3) : False := by
  have z := R.play k3 h d34.symm (by simp)
  simp only [Equiv.swap_apply_left, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne d04 d03, Equiv.swap_apply_of_ne_of_ne d14 d13, Equiv.swap_apply_of_ne_of_ne d24 d23, Equiv.swap_apply_of_ne_of_ne d45.symm d35.symm] at z
  rcases z with ⟨g,hf⟩ | g
  · exact win02341 R d23.symm d03.symm d13.symm d35 d02.symm d12.symm d25 d01 d05 d15 g.rev.flipT
  · exact win02341 R d23.symm d03.symm d13.symm d35 d02.symm d12.symm d25 d01 d05 d15 g.rev.flipT

private theorem win40150 (R : Rules V D) {k0 k1 k2 k3 k4 k5 : Fin D}
    (d01 : k0 ≠ k1) (d02 : k0 ≠ k2) (d03 : k0 ≠ k3) (d04 : k0 ≠ k4) (d05 : k0 ≠ k5) (d12 : k1 ≠ k2) (d13 : k1 ≠ k3) (d14 : k1 ≠ k4) (d15 : k1 ≠ k5) (d23 : k2 ≠ k3) (d24 : k2 ≠ k4) (d25 : k2 ≠ k5) (d34 : k3 ≠ k4) (d35 : k3 ≠ k5) (d45 : k4 ≠ k5)
    (h : Bad V k4 k0 k1 k5 k0 k0 k1 k2 k3) : False := by
  have z := R.play k2 h d24.symm (by simp)
  simp only [Equiv.swap_apply_left, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne d04 d02, Equiv.swap_apply_of_ne_of_ne d14 d12, Equiv.swap_apply_of_ne_of_ne d45.symm d25.symm] at z
  rcases z with ⟨g,hf⟩ | g
  · exact win02324 R d23 d02.symm d12.symm d25 d03.symm d13.symm d35 d01 d05 d15 g.rev
  · exact win02324 R d23 d02.symm d12.symm d25 d03.symm d13.symm d35 d01 d05 d15 g.rev

private theorem win40234 (R : Rules V D) {k0 k1 k2 k3 k4 : Fin D}
    (d01 : k0 ≠ k1) (d02 : k0 ≠ k2) (d03 : k0 ≠ k3) (d04 : k0 ≠ k4) (d12 : k1 ≠ k2) (d13 : k1 ≠ k3) (d14 : k1 ≠ k4) (d23 : k2 ≠ k3) (d24 : k2 ≠ k4) (d34 : k3 ≠ k4)
    (h : Bad V k4 k0 k2 k3 k4 k0 k1 k2 k3) : False := by
  have z := R.play k2 h d24.symm (by simp)
  simp only [Equiv.swap_apply_left, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne d04 d02, Equiv.swap_apply_of_ne_of_ne d34 d23.symm] at z
  rcases z with ⟨g,hf⟩ | g
  · exact win02041 R d23 d02.symm d12.symm d24 d03.symm d13.symm d34 d01 d04 d14 g.rev
  · exact g.legal.2.2.2.2.2.2.2.1 rfl

private theorem win01234 (R : Rules V D) {k0 k1 k2 k3 k4 : Fin D}
    (d01 : k0 ≠ k1) (d02 : k0 ≠ k2) (d03 : k0 ≠ k3) (d04 : k0 ≠ k4) (d12 : k1 ≠ k2) (d13 : k1 ≠ k3) (d14 : k1 ≠ k4) (d23 : k2 ≠ k3) (d24 : k2 ≠ k4) (d34 : k3 ≠ k4)
    (h : Bad V k0 k1 k2 k3 k4 k0 k1 k2 k3) : False := by
  have z := R.play k2 h d02 (by simp)
  simp only [Equiv.swap_apply_left, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne d01.symm d12, Equiv.swap_apply_of_ne_of_ne d03.symm d23.symm, Equiv.swap_apply_of_ne_of_ne d04.symm d24.symm] at z
  rcases z with ⟨g,hf⟩ | g
  · exact win02041 R d23 d12.symm d02.symm d24 d13.symm d03.symm d34 d01.symm d14 d04 g.rev.flipU
  · exact win02341 R d23 d12.symm d02.symm d24 d13.symm d03.symm d34 d01.symm d14 d04 g.rev.flipU

private theorem win02140 (R : Rules V D) {k0 k1 k2 k3 k4 : Fin D}
    (d01 : k0 ≠ k1) (d02 : k0 ≠ k2) (d03 : k0 ≠ k3) (d04 : k0 ≠ k4) (d12 : k1 ≠ k2) (d13 : k1 ≠ k3) (d14 : k1 ≠ k4) (d23 : k2 ≠ k3) (d24 : k2 ≠ k4) (d34 : k3 ≠ k4)
    (h : Bad V k0 k2 k1 k4 k0 k0 k1 k2 k3) : False := by
  have z := R.play k2 h d02 (by simp)
  simp only [Equiv.swap_apply_left, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne d01.symm d12, Equiv.swap_apply_of_ne_of_ne d04.symm d24.symm] at z
  rcases z with ⟨g,hf⟩ | g
  · exact win02324 R d23 d02.symm d12.symm d24 d03.symm d13.symm d34 d01 d04 d14 g.rev
  · exact g.legal.2.2.2.2.2.2.2.1 rfl

private theorem win02431 (R : Rules V D) {k0 k1 k2 k3 k4 : Fin D}
    (d01 : k0 ≠ k1) (d02 : k0 ≠ k2) (d03 : k0 ≠ k3) (d04 : k0 ≠ k4) (d12 : k1 ≠ k2) (d13 : k1 ≠ k3) (d14 : k1 ≠ k4) (d23 : k2 ≠ k3) (d24 : k2 ≠ k4) (d34 : k3 ≠ k4)
    (h : Bad V k0 k2 k4 k3 k1 k0 k1 k2 k3) : False := by
  have z := R.play k3 h d03 (by simp)
  simp only [Equiv.swap_apply_left, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne d02.symm d23, Equiv.swap_apply_of_ne_of_ne d04.symm d34.symm, Equiv.swap_apply_of_ne_of_ne d01.symm d13] at z
  rcases z with ⟨g,hf⟩ | g
  · exact win01420 R d23.symm d13.symm d03.symm d34 d12.symm d02.symm d24 d01.symm d14 d04 g.rev.flipT.flipU
  · exact g.legal.2.2.2.2.2.1 rfl

private theorem win04021 (R : Rules V D) {k0 k1 k2 k3 k4 : Fin D}
    (d01 : k0 ≠ k1) (d02 : k0 ≠ k2) (d03 : k0 ≠ k3) (d04 : k0 ≠ k4) (d12 : k1 ≠ k2) (d13 : k1 ≠ k3) (d14 : k1 ≠ k4) (d23 : k2 ≠ k3) (d24 : k2 ≠ k4) (d34 : k3 ≠ k4)
    (h : Bad V k0 k4 k0 k2 k1 k0 k1 k2 k3) : False := by
  have z := R.play k4 h d04 (by simp)
  simp only [Equiv.swap_apply_left, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne d02.symm d24, Equiv.swap_apply_of_ne_of_ne d01.symm d14] at z
  rcases z with ⟨g,hf⟩ | g
  · exact hf ⟨trivial,trivial⟩
  · exact win40421 R d01 d02 d03 d04 d12 d13 d14 d23 d24 d34 g

private theorem win04230 (R : Rules V D) {k0 k1 k2 k3 k4 : Fin D}
    (d01 : k0 ≠ k1) (d02 : k0 ≠ k2) (d03 : k0 ≠ k3) (d04 : k0 ≠ k4) (d12 : k1 ≠ k2) (d13 : k1 ≠ k3) (d14 : k1 ≠ k4) (d23 : k2 ≠ k3) (d24 : k2 ≠ k4) (d34 : k3 ≠ k4)
    (h : Bad V k0 k4 k2 k3 k0 k0 k1 k2 k3) : False := by
  have z := R.play k3 h d03 (by simp)
  simp only [Equiv.swap_apply_left, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne d04.symm d34.symm, Equiv.swap_apply_of_ne_of_ne d02.symm d23] at z
  rcases z with ⟨g,hf⟩ | g
  · exact win04120 R d23.symm d03.symm d13.symm d34 d02.symm d12.symm d24 d01 d04 d14 g.rev.flipT
  · exact g.legal.2.2.2.2.2.1 rfl

private theorem win04231 (R : Rules V D) {k0 k1 k2 k3 k4 : Fin D}
    (d01 : k0 ≠ k1) (d02 : k0 ≠ k2) (d03 : k0 ≠ k3) (d04 : k0 ≠ k4) (d12 : k1 ≠ k2) (d13 : k1 ≠ k3) (d14 : k1 ≠ k4) (d23 : k2 ≠ k3) (d24 : k2 ≠ k4) (d34 : k3 ≠ k4)
    (h : Bad V k0 k4 k2 k3 k1 k0 k1 k2 k3) : False := by
  have z := R.play k3 h d03 (by simp)
  simp only [Equiv.swap_apply_left, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne d04.symm d34.symm, Equiv.swap_apply_of_ne_of_ne d02.symm d23, Equiv.swap_apply_of_ne_of_ne d01.symm d13] at z
  rcases z with ⟨g,hf⟩ | g
  · exact win04120 R d23.symm d13.symm d03.symm d34 d12.symm d02.symm d24 d01.symm d14 d04 g.rev.flipT.flipU
  · exact g.legal.2.2.2.2.2.1 rfl

private theorem win04251 (R : Rules V D) {k0 k1 k2 k3 k4 k5 : Fin D}
    (d01 : k0 ≠ k1) (d02 : k0 ≠ k2) (d03 : k0 ≠ k3) (d04 : k0 ≠ k4) (d05 : k0 ≠ k5) (d12 : k1 ≠ k2) (d13 : k1 ≠ k3) (d14 : k1 ≠ k4) (d15 : k1 ≠ k5) (d23 : k2 ≠ k3) (d24 : k2 ≠ k4) (d25 : k2 ≠ k5) (d34 : k3 ≠ k4) (d35 : k3 ≠ k5) (d45 : k4 ≠ k5)
    (h : Bad V k0 k4 k2 k5 k1 k0 k1 k2 k3) : False := by
  have z := R.play k4 h d04 (by simp)
  simp only [Equiv.swap_apply_left, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne d02.symm d24, Equiv.swap_apply_of_ne_of_ne d05.symm d45.symm, Equiv.swap_apply_of_ne_of_ne d01.symm d14] at z
  rcases z with ⟨g,hf⟩ | g
  · exact win40251 R d01 d02 d03 d04 d05 d12 d13 d14 d15 d23 d24 d25 d34 d35 d45 g
  · exact win40251 R d01 d02 d03 d04 d05 d12 d13 d14 d15 d23 d24 d25 d34 d35 d45 g

private theorem win40235 (R : Rules V D) {k0 k1 k2 k3 k4 k5 : Fin D}
    (d01 : k0 ≠ k1) (d02 : k0 ≠ k2) (d03 : k0 ≠ k3) (d04 : k0 ≠ k4) (d05 : k0 ≠ k5) (d12 : k1 ≠ k2) (d13 : k1 ≠ k3) (d14 : k1 ≠ k4) (d15 : k1 ≠ k5) (d23 : k2 ≠ k3) (d24 : k2 ≠ k4) (d25 : k2 ≠ k5) (d34 : k3 ≠ k4) (d35 : k3 ≠ k5) (d45 : k4 ≠ k5)
    (h : Bad V k4 k0 k2 k3 k5 k0 k1 k2 k3) : False := by
  have z := R.play k1 h d14.symm (by simp)
  simp only [Equiv.swap_apply_left, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne d04 d01, Equiv.swap_apply_of_ne_of_ne d24 d12.symm, Equiv.swap_apply_of_ne_of_ne d34 d13.symm, Equiv.swap_apply_of_ne_of_ne d45.symm d15.symm] at z
  rcases z with ⟨g,hf⟩ | g
  · exact win01234 R d01.symm d12 d13 d15 d02 d03 d05 d23 d25 d35 g.flipT
  · exact win01234 R d01.symm d12 d13 d15 d02 d03 d05 d23 d25 d35 g.flipT

private theorem win40521 (R : Rules V D) {k0 k1 k2 k3 k4 k5 : Fin D}
    (d01 : k0 ≠ k1) (d02 : k0 ≠ k2) (d03 : k0 ≠ k3) (d04 : k0 ≠ k4) (d05 : k0 ≠ k5) (d12 : k1 ≠ k2) (d13 : k1 ≠ k3) (d14 : k1 ≠ k4) (d15 : k1 ≠ k5) (d23 : k2 ≠ k3) (d24 : k2 ≠ k4) (d25 : k2 ≠ k5) (d34 : k3 ≠ k4) (d35 : k3 ≠ k5) (d45 : k4 ≠ k5)
    (h : Bad V k4 k0 k5 k2 k1 k0 k1 k2 k3) : False := by
  have z := R.play k3 h d34.symm (by simp)
  simp only [Equiv.swap_apply_left, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne d04 d03, Equiv.swap_apply_of_ne_of_ne d45.symm d35.symm, Equiv.swap_apply_of_ne_of_ne d24 d23, Equiv.swap_apply_of_ne_of_ne d14 d13] at z
  rcases z with ⟨g,hf⟩ | g
  · exact win02431 R d23.symm d03.symm d13.symm d35 d02.symm d12.symm d25 d01 d05 d15 g.rev.flipT
  · exact win02431 R d23.symm d03.symm d13.symm d35 d02.symm d12.symm d25 d01 d05 d15 g.rev.flipT

private theorem win45021 (R : Rules V D) {k0 k1 k2 k3 k4 k5 : Fin D}
    (d01 : k0 ≠ k1) (d02 : k0 ≠ k2) (d03 : k0 ≠ k3) (d04 : k0 ≠ k4) (d05 : k0 ≠ k5) (d12 : k1 ≠ k2) (d13 : k1 ≠ k3) (d14 : k1 ≠ k4) (d15 : k1 ≠ k5) (d23 : k2 ≠ k3) (d24 : k2 ≠ k4) (d25 : k2 ≠ k5) (d34 : k3 ≠ k4) (d35 : k3 ≠ k5) (d45 : k4 ≠ k5)
    (h : Bad V k4 k5 k0 k2 k1 k0 k1 k2 k3) : False := by
  have z := R.play k3 h d34.symm (by simp)
  simp only [Equiv.swap_apply_left, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne d45.symm d35.symm, Equiv.swap_apply_of_ne_of_ne d04 d03, Equiv.swap_apply_of_ne_of_ne d24 d23, Equiv.swap_apply_of_ne_of_ne d14 d13] at z
  rcases z with ⟨g,hf⟩ | g
  · exact win04231 R d23.symm d03.symm d13.symm d35 d02.symm d12.symm d25 d01 d05 d15 g.rev.flipT
  · exact win04231 R d23.symm d03.symm d13.symm d35 d02.symm d12.symm d25 d01 d05 d15 g.rev.flipT

private theorem win45024 (R : Rules V D) {k0 k1 k2 k3 k4 k5 : Fin D}
    (d01 : k0 ≠ k1) (d02 : k0 ≠ k2) (d03 : k0 ≠ k3) (d04 : k0 ≠ k4) (d05 : k0 ≠ k5) (d12 : k1 ≠ k2) (d13 : k1 ≠ k3) (d14 : k1 ≠ k4) (d15 : k1 ≠ k5) (d23 : k2 ≠ k3) (d24 : k2 ≠ k4) (d25 : k2 ≠ k5) (d34 : k3 ≠ k4) (d35 : k3 ≠ k5) (d45 : k4 ≠ k5)
    (h : Bad V k4 k5 k0 k2 k4 k0 k1 k2 k3) : False := by
  have z := R.play k3 h d34.symm (by simp)
  simp only [Equiv.swap_apply_left, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne d45.symm d35.symm, Equiv.swap_apply_of_ne_of_ne d04 d03, Equiv.swap_apply_of_ne_of_ne d24 d23] at z
  rcases z with ⟨g,hf⟩ | g
  · exact win04251 R d23.symm d03.symm d13.symm d35 d34 d02.symm d12.symm d25 d24 d01 d05 d04 d15 d14 d45.symm g.rev.flipT
  · exact g.legal.2.2.2.2.2.2.2.2 rfl

private theorem win45026 (R : Rules V D) {k0 k1 k2 k3 k4 k5 k6 : Fin D}
    (d01 : k0 ≠ k1) (d02 : k0 ≠ k2) (d03 : k0 ≠ k3) (d04 : k0 ≠ k4) (d05 : k0 ≠ k5) (d06 : k0 ≠ k6) (d12 : k1 ≠ k2) (d13 : k1 ≠ k3) (d14 : k1 ≠ k4) (d15 : k1 ≠ k5) (d16 : k1 ≠ k6) (d23 : k2 ≠ k3) (d24 : k2 ≠ k4) (d25 : k2 ≠ k5) (d26 : k2 ≠ k6) (d34 : k3 ≠ k4) (d35 : k3 ≠ k5) (d36 : k3 ≠ k6) (d45 : k4 ≠ k5) (d46 : k4 ≠ k6) (d56 : k5 ≠ k6)
    (h : Bad V k4 k5 k0 k2 k6 k0 k1 k2 k3) : False := by
  have z := R.play k3 h d34.symm (by simp)
  simp only [Equiv.swap_apply_left, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne d45.symm d35.symm, Equiv.swap_apply_of_ne_of_ne d04 d03, Equiv.swap_apply_of_ne_of_ne d24 d23, Equiv.swap_apply_of_ne_of_ne d46.symm d36.symm] at z
  rcases z with ⟨g,hf⟩ | g
  · exact win04251 R d23.symm d03.symm d13.symm d35 d36 d02.symm d12.symm d25 d26 d01 d05 d06 d15 d16 d56 g.rev.flipT
  · exact win04251 R d23.symm d03.symm d13.symm d35 d36 d02.symm d12.symm d25 d26 d01 d05 d06 d15 d16 d56 g.rev.flipT

private theorem win04125 (R : Rules V D) {k0 k1 k2 k3 k4 k5 : Fin D}
    (d01 : k0 ≠ k1) (d02 : k0 ≠ k2) (d03 : k0 ≠ k3) (d04 : k0 ≠ k4) (d05 : k0 ≠ k5) (d12 : k1 ≠ k2) (d13 : k1 ≠ k3) (d14 : k1 ≠ k4) (d15 : k1 ≠ k5) (d23 : k2 ≠ k3) (d24 : k2 ≠ k4) (d25 : k2 ≠ k5) (d34 : k3 ≠ k4) (d35 : k3 ≠ k5) (d45 : k4 ≠ k5)
    (h : Bad V k0 k4 k1 k2 k5 k0 k1 k2 k3) : False := by
  have z := R.play k3 h d03 (by simp)
  simp only [Equiv.swap_apply_left, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne d04.symm d34.symm, Equiv.swap_apply_of_ne_of_ne d01.symm d13, Equiv.swap_apply_of_ne_of_ne d02.symm d23, Equiv.swap_apply_of_ne_of_ne d05.symm d35.symm] at z
  rcases z with ⟨g,hf⟩ | g
  · exact win04251 R d23.symm d13.symm d03.symm d34 d35 d12.symm d02.symm d24 d25 d01.symm d14 d15 d04 d05 d45 g.rev.flipT.flipU
  · exact win04251 R d23.symm d13.symm d03.symm d34 d35 d12.symm d02.symm d24 d25 d01.symm d14 d15 d04 d05 d45 g.rev.flipT.flipU

private theorem win04235 (R : Rules V D) {k0 k1 k2 k3 k4 k5 : Fin D}
    (d01 : k0 ≠ k1) (d02 : k0 ≠ k2) (d03 : k0 ≠ k3) (d04 : k0 ≠ k4) (d05 : k0 ≠ k5) (d12 : k1 ≠ k2) (d13 : k1 ≠ k3) (d14 : k1 ≠ k4) (d15 : k1 ≠ k5) (d23 : k2 ≠ k3) (d24 : k2 ≠ k4) (d25 : k2 ≠ k5) (d34 : k3 ≠ k4) (d35 : k3 ≠ k5) (d45 : k4 ≠ k5)
    (h : Bad V k0 k4 k2 k3 k5 k0 k1 k2 k3) : False := by
  have z := R.play k4 h d04 (by simp)
  simp only [Equiv.swap_apply_left, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne d02.symm d24, Equiv.swap_apply_of_ne_of_ne d03.symm d34, Equiv.swap_apply_of_ne_of_ne d05.symm d45.symm] at z
  rcases z with ⟨g,hf⟩ | g
  · exact win40235 R d01 d02 d03 d04 d05 d12 d13 d14 d15 d23 d24 d25 d34 d35 d45 g
  · exact win40235 R d01 d02 d03 d04 d05 d12 d13 d14 d15 d23 d24 d25 d34 d35 d45 g

private theorem win04250 (R : Rules V D) {k0 k1 k2 k3 k4 k5 : Fin D}
    (d01 : k0 ≠ k1) (d02 : k0 ≠ k2) (d03 : k0 ≠ k3) (d04 : k0 ≠ k4) (d05 : k0 ≠ k5) (d12 : k1 ≠ k2) (d13 : k1 ≠ k3) (d14 : k1 ≠ k4) (d15 : k1 ≠ k5) (d23 : k2 ≠ k3) (d24 : k2 ≠ k4) (d25 : k2 ≠ k5) (d34 : k3 ≠ k4) (d35 : k3 ≠ k5) (d45 : k4 ≠ k5)
    (h : Bad V k0 k4 k2 k5 k0 k0 k1 k2 k3) : False := by
  have z := R.play k3 h d03 (by simp)
  simp only [Equiv.swap_apply_left, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne d04.symm d34.symm, Equiv.swap_apply_of_ne_of_ne d02.symm d23, Equiv.swap_apply_of_ne_of_ne d05.symm d35.symm] at z
  rcases z with ⟨g,hf⟩ | g
  · exact win04125 R d23.symm d03.symm d13.symm d34 d35 d02.symm d12.symm d24 d25 d01 d04 d05 d14 d15 d45 g.rev.flipT
  · exact g.legal.2.2.2.2.2.2.2.2 rfl

private theorem win04521 (R : Rules V D) {k0 k1 k2 k3 k4 k5 : Fin D}
    (d01 : k0 ≠ k1) (d02 : k0 ≠ k2) (d03 : k0 ≠ k3) (d04 : k0 ≠ k4) (d05 : k0 ≠ k5) (d12 : k1 ≠ k2) (d13 : k1 ≠ k3) (d14 : k1 ≠ k4) (d15 : k1 ≠ k5) (d23 : k2 ≠ k3) (d24 : k2 ≠ k4) (d25 : k2 ≠ k5) (d34 : k3 ≠ k4) (d35 : k3 ≠ k5) (d45 : k4 ≠ k5)
    (h : Bad V k0 k4 k5 k2 k1 k0 k1 k2 k3) : False := by
  have z := R.play k4 h d04 (by simp)
  simp only [Equiv.swap_apply_left, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne d05.symm d45.symm, Equiv.swap_apply_of_ne_of_ne d02.symm d24, Equiv.swap_apply_of_ne_of_ne d01.symm d14] at z
  rcases z with ⟨g,hf⟩ | g
  · exact win40521 R d01 d02 d03 d04 d05 d12 d13 d14 d15 d23 d24 d25 d34 d35 d45 g
  · exact win40521 R d01 d02 d03 d04 d05 d12 d13 d14 d15 d23 d24 d25 d34 d35 d45 g

private theorem win45041 (R : Rules V D) {k0 k1 k2 k3 k4 k5 : Fin D}
    (d01 : k0 ≠ k1) (d02 : k0 ≠ k2) (d03 : k0 ≠ k3) (d04 : k0 ≠ k4) (d05 : k0 ≠ k5) (d12 : k1 ≠ k2) (d13 : k1 ≠ k3) (d14 : k1 ≠ k4) (d15 : k1 ≠ k5) (d23 : k2 ≠ k3) (d24 : k2 ≠ k4) (d25 : k2 ≠ k5) (d34 : k3 ≠ k4) (d35 : k3 ≠ k5) (d45 : k4 ≠ k5)
    (h : Bad V k4 k5 k0 k4 k1 k0 k1 k2 k3) : False := by
  have z := R.play k2 h d24.symm (by simp)
  simp only [Equiv.swap_apply_left, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne d45.symm d25.symm, Equiv.swap_apply_of_ne_of_ne d04 d02, Equiv.swap_apply_of_ne_of_ne d14 d12] at z
  rcases z with ⟨g,hf⟩ | g
  · exact win04235 R d23 d02.symm d12.symm d25 d24 d03.symm d13.symm d35 d34 d01 d05 d04 d15 d14 d45.symm g.rev
  · exact win04230 R d23 d02.symm d12.symm d25 d03.symm d13.symm d35 d01 d05 d15 g.rev

private theorem win45061 (R : Rules V D) {k0 k1 k2 k3 k4 k5 k6 : Fin D}
    (d01 : k0 ≠ k1) (d02 : k0 ≠ k2) (d03 : k0 ≠ k3) (d04 : k0 ≠ k4) (d05 : k0 ≠ k5) (d06 : k0 ≠ k6) (d12 : k1 ≠ k2) (d13 : k1 ≠ k3) (d14 : k1 ≠ k4) (d15 : k1 ≠ k5) (d16 : k1 ≠ k6) (d23 : k2 ≠ k3) (d24 : k2 ≠ k4) (d25 : k2 ≠ k5) (d26 : k2 ≠ k6) (d34 : k3 ≠ k4) (d35 : k3 ≠ k5) (d36 : k3 ≠ k6) (d45 : k4 ≠ k5) (d46 : k4 ≠ k6) (d56 : k5 ≠ k6)
    (h : Bad V k4 k5 k0 k6 k1 k0 k1 k2 k3) : False := by
  have z := R.play k2 h d24.symm (by simp)
  simp only [Equiv.swap_apply_left, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne d45.symm d25.symm, Equiv.swap_apply_of_ne_of_ne d04 d02, Equiv.swap_apply_of_ne_of_ne d46.symm d26.symm, Equiv.swap_apply_of_ne_of_ne d14 d12] at z
  rcases z with ⟨g,hf⟩ | g
  · exact win04235 R d23 d02.symm d12.symm d25 d26 d03.symm d13.symm d35 d36 d01 d05 d06 d15 d16 d56 g.rev
  · exact win04235 R d23 d02.symm d12.symm d25 d26 d03.symm d13.symm d35 d36 d01 d05 d06 d15 d16 d56 g.rev

private theorem win45420 (R : Rules V D) {k0 k1 k2 k3 k4 k5 : Fin D}
    (d01 : k0 ≠ k1) (d02 : k0 ≠ k2) (d03 : k0 ≠ k3) (d04 : k0 ≠ k4) (d05 : k0 ≠ k5) (d12 : k1 ≠ k2) (d13 : k1 ≠ k3) (d14 : k1 ≠ k4) (d15 : k1 ≠ k5) (d23 : k2 ≠ k3) (d24 : k2 ≠ k4) (d25 : k2 ≠ k5) (d34 : k3 ≠ k4) (d35 : k3 ≠ k5) (d45 : k4 ≠ k5)
    (h : Bad V k4 k5 k4 k2 k0 k0 k1 k2 k3) : False := by
  have z := R.play k1 h d14.symm (by simp)
  simp only [Equiv.swap_apply_left, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne d45.symm d15.symm, Equiv.swap_apply_of_ne_of_ne d24 d12.symm, Equiv.swap_apply_of_ne_of_ne d04 d01] at z
  rcases z with ⟨g,hf⟩ | g
  · exact win04521 R d01.symm d12 d13 d15 d14 d02 d03 d05 d04 d23 d25 d24 d35 d34 d45.symm g.flipT
  · exact win04021 R d01.symm d12 d13 d15 d02 d03 d05 d23 d25 d35 g.flipT

private theorem win45620 (R : Rules V D) {k0 k1 k2 k3 k4 k5 k6 : Fin D}
    (d01 : k0 ≠ k1) (d02 : k0 ≠ k2) (d03 : k0 ≠ k3) (d04 : k0 ≠ k4) (d05 : k0 ≠ k5) (d06 : k0 ≠ k6) (d12 : k1 ≠ k2) (d13 : k1 ≠ k3) (d14 : k1 ≠ k4) (d15 : k1 ≠ k5) (d16 : k1 ≠ k6) (d23 : k2 ≠ k3) (d24 : k2 ≠ k4) (d25 : k2 ≠ k5) (d26 : k2 ≠ k6) (d34 : k3 ≠ k4) (d35 : k3 ≠ k5) (d36 : k3 ≠ k6) (d45 : k4 ≠ k5) (d46 : k4 ≠ k6) (d56 : k5 ≠ k6)
    (h : Bad V k4 k5 k6 k2 k0 k0 k1 k2 k3) : False := by
  have z := R.play k1 h d14.symm (by simp)
  simp only [Equiv.swap_apply_left, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne d45.symm d15.symm, Equiv.swap_apply_of_ne_of_ne d46.symm d16.symm, Equiv.swap_apply_of_ne_of_ne d24 d12.symm, Equiv.swap_apply_of_ne_of_ne d04 d01] at z
  rcases z with ⟨g,hf⟩ | g
  · exact win04521 R d01.symm d12 d13 d15 d16 d02 d03 d05 d06 d23 d25 d26 d35 d36 d56 g.flipT
  · exact win04521 R d01.symm d12 d13 d15 d16 d02 d03 d05 d06 d23 d25 d26 d35 d36 d56 g.flipT

private theorem win04025 (R : Rules V D) {k0 k1 k2 k3 k4 k5 : Fin D}
    (d01 : k0 ≠ k1) (d02 : k0 ≠ k2) (d03 : k0 ≠ k3) (d04 : k0 ≠ k4) (d05 : k0 ≠ k5) (d12 : k1 ≠ k2) (d13 : k1 ≠ k3) (d14 : k1 ≠ k4) (d15 : k1 ≠ k5) (d23 : k2 ≠ k3) (d24 : k2 ≠ k4) (d25 : k2 ≠ k5) (d34 : k3 ≠ k4) (d35 : k3 ≠ k5) (d45 : k4 ≠ k5)
    (h : Bad V k0 k4 k0 k2 k5 k0 k1 k2 k3) : False := by
  have z := R.play k2 h d02 (by simp)
  simp only [Equiv.swap_apply_left, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne d04.symm d24.symm, Equiv.swap_apply_of_ne_of_ne d05.symm d25.symm] at z
  rcases z with ⟨g,hf⟩ | g
  · exact win04250 R d23 d02.symm d12.symm d24 d25 d03.symm d13.symm d34 d35 d01 d04 d05 d14 d15 d45 g.rev
  · exact g.legal.2.2.2.2.2.1 rfl

private theorem win04150 (R : Rules V D) {k0 k1 k2 k3 k4 k5 : Fin D}
    (d01 : k0 ≠ k1) (d02 : k0 ≠ k2) (d03 : k0 ≠ k3) (d04 : k0 ≠ k4) (d05 : k0 ≠ k5) (d12 : k1 ≠ k2) (d13 : k1 ≠ k3) (d14 : k1 ≠ k4) (d15 : k1 ≠ k5) (d23 : k2 ≠ k3) (d24 : k2 ≠ k4) (d25 : k2 ≠ k5) (d34 : k3 ≠ k4) (d35 : k3 ≠ k5) (d45 : k4 ≠ k5)
    (h : Bad V k0 k4 k1 k5 k0 k0 k1 k2 k3) : False := by
  have z := R.play k2 h d02 (by simp)
  simp only [Equiv.swap_apply_left, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne d04.symm d24.symm, Equiv.swap_apply_of_ne_of_ne d01.symm d12, Equiv.swap_apply_of_ne_of_ne d05.symm d25.symm] at z
  rcases z with ⟨g,hf⟩ | g
  · exact win04235 R d23 d12.symm d02.symm d24 d25 d13.symm d03.symm d34 d35 d01.symm d14 d15 d04 d05 d45 g.rev.flipU
  · exact g.legal.2.2.2.2.2.2.2.1 rfl

private theorem win04520 (R : Rules V D) {k0 k1 k2 k3 k4 k5 : Fin D}
    (d01 : k0 ≠ k1) (d02 : k0 ≠ k2) (d03 : k0 ≠ k3) (d04 : k0 ≠ k4) (d05 : k0 ≠ k5) (d12 : k1 ≠ k2) (d13 : k1 ≠ k3) (d14 : k1 ≠ k4) (d15 : k1 ≠ k5) (d23 : k2 ≠ k3) (d24 : k2 ≠ k4) (d25 : k2 ≠ k5) (d34 : k3 ≠ k4) (d35 : k3 ≠ k5) (d45 : k4 ≠ k5)
    (h : Bad V k0 k4 k5 k2 k0 k0 k1 k2 k3) : False := by
  have z := R.play k3 h d03 (by simp)
  simp only [Equiv.swap_apply_left, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne d04.symm d34.symm, Equiv.swap_apply_of_ne_of_ne d05.symm d35.symm, Equiv.swap_apply_of_ne_of_ne d02.symm d23] at z
  rcases z with ⟨g,hf⟩ | g
  · exact win04521 R d23.symm d03.symm d13.symm d34 d35 d02.symm d12.symm d24 d25 d01 d04 d05 d14 d15 d45 g.rev.flipT
  · exact g.legal.2.2.2.2.2.2.2.2 rfl

private theorem win40425 (R : Rules V D) {k0 k1 k2 k3 k4 k5 : Fin D}
    (d01 : k0 ≠ k1) (d02 : k0 ≠ k2) (d03 : k0 ≠ k3) (d04 : k0 ≠ k4) (d05 : k0 ≠ k5) (d12 : k1 ≠ k2) (d13 : k1 ≠ k3) (d14 : k1 ≠ k4) (d15 : k1 ≠ k5) (d23 : k2 ≠ k3) (d24 : k2 ≠ k4) (d25 : k2 ≠ k5) (d34 : k3 ≠ k4) (d35 : k3 ≠ k5) (d45 : k4 ≠ k5)
    (h : Bad V k4 k0 k4 k2 k5 k0 k1 k2 k3) : False := by
  have z := R.play k0 h d04.symm (by simp)
  simp only [Equiv.swap_apply_left, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne d24 d02.symm, Equiv.swap_apply_of_ne_of_ne d45.symm d05.symm] at z
  rcases z with ⟨g,hf⟩ | g
  · exact hf ⟨trivial,trivial⟩
  · exact win04025 R d01 d02 d03 d04 d05 d12 d13 d14 d15 d23 d24 d25 d34 d35 d45 g

private theorem win04051 (R : Rules V D) {k0 k1 k2 k3 k4 k5 : Fin D}
    (d01 : k0 ≠ k1) (d02 : k0 ≠ k2) (d03 : k0 ≠ k3) (d04 : k0 ≠ k4) (d05 : k0 ≠ k5) (d12 : k1 ≠ k2) (d13 : k1 ≠ k3) (d14 : k1 ≠ k4) (d15 : k1 ≠ k5) (d23 : k2 ≠ k3) (d24 : k2 ≠ k4) (d25 : k2 ≠ k5) (d34 : k3 ≠ k4) (d35 : k3 ≠ k5) (d45 : k4 ≠ k5)
    (h : Bad V k0 k4 k0 k5 k1 k0 k1 k2 k3) : False := by
  have z := R.play k5 h d05 (by simp)
  simp only [Equiv.swap_apply_left, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne d04.symm d45, Equiv.swap_apply_of_ne_of_ne d01.symm d15] at z
  rcases z with ⟨g,hf⟩ | g
  · exact win45041 R d01 d02 d03 d05 d04 d12 d13 d15 d14 d23 d25 d24 d35 d34 d45.symm g
  · exact g.legal.2.2.2.2.2.1 rfl

private theorem win40451 (R : Rules V D) {k0 k1 k2 k3 k4 k5 : Fin D}
    (d01 : k0 ≠ k1) (d02 : k0 ≠ k2) (d03 : k0 ≠ k3) (d04 : k0 ≠ k4) (d05 : k0 ≠ k5) (d12 : k1 ≠ k2) (d13 : k1 ≠ k3) (d14 : k1 ≠ k4) (d15 : k1 ≠ k5) (d23 : k2 ≠ k3) (d24 : k2 ≠ k4) (d25 : k2 ≠ k5) (d34 : k3 ≠ k4) (d35 : k3 ≠ k5) (d45 : k4 ≠ k5)
    (h : Bad V k4 k0 k4 k5 k1 k0 k1 k2 k3) : False := by
  have z := R.play k0 h d04.symm (by simp)
  simp only [Equiv.swap_apply_left, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne d45.symm d05.symm, Equiv.swap_apply_of_ne_of_ne d14 d01.symm] at z
  rcases z with ⟨g,hf⟩ | g
  · exact hf ⟨trivial,trivial⟩
  · exact win04051 R d01 d02 d03 d04 d05 d12 d13 d14 d15 d23 d24 d25 d34 d35 d45 g

private theorem win01425 (R : Rules V D) {k0 k1 k2 k3 k4 k5 : Fin D}
    (d01 : k0 ≠ k1) (d02 : k0 ≠ k2) (d03 : k0 ≠ k3) (d04 : k0 ≠ k4) (d05 : k0 ≠ k5) (d12 : k1 ≠ k2) (d13 : k1 ≠ k3) (d14 : k1 ≠ k4) (d15 : k1 ≠ k5) (d23 : k2 ≠ k3) (d24 : k2 ≠ k4) (d25 : k2 ≠ k5) (d34 : k3 ≠ k4) (d35 : k3 ≠ k5) (d45 : k4 ≠ k5)
    (h : Bad V k0 k1 k4 k2 k5 k0 k1 k2 k3) : False := by
  have z := R.play k4 h d04 (by simp)
  simp only [Equiv.swap_apply_left, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne d01.symm d14, Equiv.swap_apply_of_ne_of_ne d02.symm d24, Equiv.swap_apply_of_ne_of_ne d05.symm d45.symm] at z
  rcases z with ⟨g,hf⟩ | g
  · exact win40425 R d01.symm d12 d13 d14 d15 d02 d03 d04 d05 d23 d24 d25 d34 d35 d45 g.flipT
  · exact win40125 R d01.symm d12 d13 d14 d15 d02 d03 d04 d05 d23 d24 d25 d34 d35 d45 g.flipT

private theorem win02451 (R : Rules V D) {k0 k1 k2 k3 k4 k5 : Fin D}
    (d01 : k0 ≠ k1) (d02 : k0 ≠ k2) (d03 : k0 ≠ k3) (d04 : k0 ≠ k4) (d05 : k0 ≠ k5) (d12 : k1 ≠ k2) (d13 : k1 ≠ k3) (d14 : k1 ≠ k4) (d15 : k1 ≠ k5) (d23 : k2 ≠ k3) (d24 : k2 ≠ k4) (d25 : k2 ≠ k5) (d34 : k3 ≠ k4) (d35 : k3 ≠ k5) (d45 : k4 ≠ k5)
    (h : Bad V k0 k2 k4 k5 k1 k0 k1 k2 k3) : False := by
  have z := R.play k4 h d04 (by simp)
  simp only [Equiv.swap_apply_left, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne d02.symm d24, Equiv.swap_apply_of_ne_of_ne d05.symm d45.symm, Equiv.swap_apply_of_ne_of_ne d01.symm d14] at z
  rcases z with ⟨g,hf⟩ | g
  · exact win40425 R d23 d12.symm d02.symm d24 d25 d13.symm d03.symm d34 d35 d01.symm d14 d15 d04 d05 d45 g.rev.flipU
  · exact win40235 R d23 d02.symm d12.symm d24 d25 d03.symm d13.symm d34 d35 d01 d04 d05 d14 d15 d45 g.rev

private theorem win40524 (R : Rules V D) {k0 k1 k2 k3 k4 k5 : Fin D}
    (d01 : k0 ≠ k1) (d02 : k0 ≠ k2) (d03 : k0 ≠ k3) (d04 : k0 ≠ k4) (d05 : k0 ≠ k5) (d12 : k1 ≠ k2) (d13 : k1 ≠ k3) (d14 : k1 ≠ k4) (d15 : k1 ≠ k5) (d23 : k2 ≠ k3) (d24 : k2 ≠ k4) (d25 : k2 ≠ k5) (d34 : k3 ≠ k4) (d35 : k3 ≠ k5) (d45 : k4 ≠ k5)
    (h : Bad V k4 k0 k5 k2 k4 k0 k1 k2 k3) : False := by
  have z := R.play k3 h d34.symm (by simp)
  simp only [Equiv.swap_apply_left, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne d04 d03, Equiv.swap_apply_of_ne_of_ne d45.symm d35.symm, Equiv.swap_apply_of_ne_of_ne d24 d23] at z
  rcases z with ⟨g,hf⟩ | g
  · exact win02451 R d23.symm d03.symm d13.symm d35 d34 d02.symm d12.symm d25 d24 d01 d05 d04 d15 d14 d45.symm g.rev.flipT
  · exact g.legal.2.2.2.2.2.2.2.2 rfl

private theorem win40526 (R : Rules V D) {k0 k1 k2 k3 k4 k5 k6 : Fin D}
    (d01 : k0 ≠ k1) (d02 : k0 ≠ k2) (d03 : k0 ≠ k3) (d04 : k0 ≠ k4) (d05 : k0 ≠ k5) (d06 : k0 ≠ k6) (d12 : k1 ≠ k2) (d13 : k1 ≠ k3) (d14 : k1 ≠ k4) (d15 : k1 ≠ k5) (d16 : k1 ≠ k6) (d23 : k2 ≠ k3) (d24 : k2 ≠ k4) (d25 : k2 ≠ k5) (d26 : k2 ≠ k6) (d34 : k3 ≠ k4) (d35 : k3 ≠ k5) (d36 : k3 ≠ k6) (d45 : k4 ≠ k5) (d46 : k4 ≠ k6) (d56 : k5 ≠ k6)
    (h : Bad V k4 k0 k5 k2 k6 k0 k1 k2 k3) : False := by
  have z := R.play k1 h d14.symm (by simp)
  simp only [Equiv.swap_apply_left, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne d04 d01, Equiv.swap_apply_of_ne_of_ne d45.symm d15.symm, Equiv.swap_apply_of_ne_of_ne d24 d12.symm, Equiv.swap_apply_of_ne_of_ne d46.symm d16.symm] at z
  rcases z with ⟨g,hf⟩ | g
  · exact win01425 R d01.symm d12 d13 d15 d16 d02 d03 d05 d06 d23 d25 d26 d35 d36 d56 g.flipT
  · exact win01425 R d01.symm d12 d13 d15 d16 d02 d03 d05 d06 d23 d25 d26 d35 d36 d56 g.flipT

private theorem win02435 (R : Rules V D) {k0 k1 k2 k3 k4 k5 : Fin D}
    (d01 : k0 ≠ k1) (d02 : k0 ≠ k2) (d03 : k0 ≠ k3) (d04 : k0 ≠ k4) (d05 : k0 ≠ k5) (d12 : k1 ≠ k2) (d13 : k1 ≠ k3) (d14 : k1 ≠ k4) (d15 : k1 ≠ k5) (d23 : k2 ≠ k3) (d24 : k2 ≠ k4) (d25 : k2 ≠ k5) (d34 : k3 ≠ k4) (d35 : k3 ≠ k5) (d45 : k4 ≠ k5)
    (h : Bad V k0 k2 k4 k3 k5 k0 k1 k2 k3) : False := by
  have z := R.play k2 h d02 (by simp)
  simp only [Equiv.swap_apply_left, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne d04.symm d24.symm, Equiv.swap_apply_of_ne_of_ne d03.symm d23.symm, Equiv.swap_apply_of_ne_of_ne d05.symm d25.symm] at z
  rcases z with ⟨g,hf⟩ | g
  · exact win02451 R d23 d02.symm d12.symm d24 d25 d03.symm d13.symm d34 d35 d01 d04 d05 d14 d15 d45 g.rev
  · exact win02451 R d23 d02.symm d12.symm d24 d25 d03.symm d13.symm d34 d35 d01 d04 d05 d14 d15 d45 g.rev

private theorem win02450 (R : Rules V D) {k0 k1 k2 k3 k4 k5 : Fin D}
    (d01 : k0 ≠ k1) (d02 : k0 ≠ k2) (d03 : k0 ≠ k3) (d04 : k0 ≠ k4) (d05 : k0 ≠ k5) (d12 : k1 ≠ k2) (d13 : k1 ≠ k3) (d14 : k1 ≠ k4) (d15 : k1 ≠ k5) (d23 : k2 ≠ k3) (d24 : k2 ≠ k4) (d25 : k2 ≠ k5) (d34 : k3 ≠ k4) (d35 : k3 ≠ k5) (d45 : k4 ≠ k5)
    (h : Bad V k0 k2 k4 k5 k0 k0 k1 k2 k3) : False := by
  have z := R.play k3 h d03 (by simp)
  simp only [Equiv.swap_apply_left, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne d02.symm d23, Equiv.swap_apply_of_ne_of_ne d04.symm d34.symm, Equiv.swap_apply_of_ne_of_ne d05.symm d35.symm] at z
  rcases z with ⟨g,hf⟩ | g
  · exact win01425 R d23.symm d03.symm d13.symm d34 d35 d02.symm d12.symm d24 d25 d01 d04 d05 d14 d15 d45 g.rev.flipT
  · exact g.legal.2.2.2.2.2.2.2.2 rfl

private theorem win40541 (R : Rules V D) {k0 k1 k2 k3 k4 k5 : Fin D}
    (d01 : k0 ≠ k1) (d02 : k0 ≠ k2) (d03 : k0 ≠ k3) (d04 : k0 ≠ k4) (d05 : k0 ≠ k5) (d12 : k1 ≠ k2) (d13 : k1 ≠ k3) (d14 : k1 ≠ k4) (d15 : k1 ≠ k5) (d23 : k2 ≠ k3) (d24 : k2 ≠ k4) (d25 : k2 ≠ k5) (d34 : k3 ≠ k4) (d35 : k3 ≠ k5) (d45 : k4 ≠ k5)
    (h : Bad V k4 k0 k5 k4 k1 k0 k1 k2 k3) : False := by
  have z := R.play k2 h d24.symm (by simp)
  simp only [Equiv.swap_apply_left, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne d04 d02, Equiv.swap_apply_of_ne_of_ne d45.symm d25.symm, Equiv.swap_apply_of_ne_of_ne d14 d12] at z
  rcases z with ⟨g,hf⟩ | g
  · exact win02435 R d23 d02.symm d12.symm d25 d24 d03.symm d13.symm d35 d34 d01 d05 d04 d15 d14 d45.symm g.rev
  · exact win02430 R d23 d02.symm d12.symm d25 d03.symm d13.symm d35 d01 d05 d15 g.rev

private theorem win40561 (R : Rules V D) {k0 k1 k2 k3 k4 k5 k6 : Fin D}
    (d01 : k0 ≠ k1) (d02 : k0 ≠ k2) (d03 : k0 ≠ k3) (d04 : k0 ≠ k4) (d05 : k0 ≠ k5) (d06 : k0 ≠ k6) (d12 : k1 ≠ k2) (d13 : k1 ≠ k3) (d14 : k1 ≠ k4) (d15 : k1 ≠ k5) (d16 : k1 ≠ k6) (d23 : k2 ≠ k3) (d24 : k2 ≠ k4) (d25 : k2 ≠ k5) (d26 : k2 ≠ k6) (d34 : k3 ≠ k4) (d35 : k3 ≠ k5) (d36 : k3 ≠ k6) (d45 : k4 ≠ k5) (d46 : k4 ≠ k6) (d56 : k5 ≠ k6)
    (h : Bad V k4 k0 k5 k6 k1 k0 k1 k2 k3) : False := by
  have z := R.play k2 h d24.symm (by simp)
  simp only [Equiv.swap_apply_left, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne d04 d02, Equiv.swap_apply_of_ne_of_ne d45.symm d25.symm, Equiv.swap_apply_of_ne_of_ne d46.symm d26.symm, Equiv.swap_apply_of_ne_of_ne d14 d12] at z
  rcases z with ⟨g,hf⟩ | g
  · exact win02435 R d23 d02.symm d12.symm d25 d26 d03.symm d13.symm d35 d36 d01 d05 d06 d15 d16 d56 g.rev
  · exact win02435 R d23 d02.symm d12.symm d25 d26 d03.symm d13.symm d35 d36 d01 d05 d06 d15 d16 d56 g.rev

private theorem win01450 (R : Rules V D) {k0 k1 k2 k3 k4 k5 : Fin D}
    (d01 : k0 ≠ k1) (d02 : k0 ≠ k2) (d03 : k0 ≠ k3) (d04 : k0 ≠ k4) (d05 : k0 ≠ k5) (d12 : k1 ≠ k2) (d13 : k1 ≠ k3) (d14 : k1 ≠ k4) (d15 : k1 ≠ k5) (d23 : k2 ≠ k3) (d24 : k2 ≠ k4) (d25 : k2 ≠ k5) (d34 : k3 ≠ k4) (d35 : k3 ≠ k5) (d45 : k4 ≠ k5)
    (h : Bad V k0 k1 k4 k5 k0 k0 k1 k2 k3) : False := by
  have z := R.play k2 h d02 (by simp)
  simp only [Equiv.swap_apply_left, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne d01.symm d12, Equiv.swap_apply_of_ne_of_ne d04.symm d24.symm, Equiv.swap_apply_of_ne_of_ne d05.symm d25.symm] at z
  rcases z with ⟨g,hf⟩ | g
  · exact win02435 R d23 d12.symm d02.symm d24 d25 d13.symm d03.symm d34 d35 d01.symm d14 d15 d04 d05 d45 g.rev.flipU
  · exact g.legal.2.2.2.2.2.2.2.1 rfl

private theorem win02425 (R : Rules V D) {k0 k1 k2 k3 k4 k5 : Fin D}
    (d01 : k0 ≠ k1) (d02 : k0 ≠ k2) (d03 : k0 ≠ k3) (d04 : k0 ≠ k4) (d05 : k0 ≠ k5) (d12 : k1 ≠ k2) (d13 : k1 ≠ k3) (d14 : k1 ≠ k4) (d15 : k1 ≠ k5) (d23 : k2 ≠ k3) (d24 : k2 ≠ k4) (d25 : k2 ≠ k5) (d34 : k3 ≠ k4) (d35 : k3 ≠ k5) (d45 : k4 ≠ k5)
    (h : Bad V k0 k2 k4 k2 k5 k0 k1 k2 k3) : False := by
  have z := R.play k2 h d02 (by simp)
  simp only [Equiv.swap_apply_left, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne d04.symm d24.symm, Equiv.swap_apply_of_ne_of_ne d05.symm d25.symm] at z
  rcases z with ⟨g,hf⟩ | g
  · exact win02450 R d23 d02.symm d12.symm d24 d25 d03.symm d13.symm d34 d35 d01 d04 d05 d14 d15 d45 g.rev
  · exact g.legal.2.2.2.2.2.1 rfl

private theorem win04524 (R : Rules V D) {k0 k1 k2 k3 k4 k5 : Fin D}
    (d01 : k0 ≠ k1) (d02 : k0 ≠ k2) (d03 : k0 ≠ k3) (d04 : k0 ≠ k4) (d05 : k0 ≠ k5) (d12 : k1 ≠ k2) (d13 : k1 ≠ k3) (d14 : k1 ≠ k4) (d15 : k1 ≠ k5) (d23 : k2 ≠ k3) (d24 : k2 ≠ k4) (d25 : k2 ≠ k5) (d34 : k3 ≠ k4) (d35 : k3 ≠ k5) (d45 : k4 ≠ k5)
    (h : Bad V k0 k4 k5 k2 k4 k0 k1 k2 k3) : False := by
  have z := R.play k4 h d04 (by simp)
  simp only [Equiv.swap_apply_left, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne d05.symm d45.symm, Equiv.swap_apply_of_ne_of_ne d02.symm d24] at z
  rcases z with ⟨g,hf⟩ | g
  · exact win40524 R d01 d02 d03 d04 d05 d12 d13 d14 d15 d23 d24 d25 d34 d35 d45 g
  · exact win40520 R d01 d02 d03 d04 d05 d12 d13 d14 d15 d23 d24 d25 d34 d35 d45 g

private theorem win04526 (R : Rules V D) {k0 k1 k2 k3 k4 k5 k6 : Fin D}
    (d01 : k0 ≠ k1) (d02 : k0 ≠ k2) (d03 : k0 ≠ k3) (d04 : k0 ≠ k4) (d05 : k0 ≠ k5) (d06 : k0 ≠ k6) (d12 : k1 ≠ k2) (d13 : k1 ≠ k3) (d14 : k1 ≠ k4) (d15 : k1 ≠ k5) (d16 : k1 ≠ k6) (d23 : k2 ≠ k3) (d24 : k2 ≠ k4) (d25 : k2 ≠ k5) (d26 : k2 ≠ k6) (d34 : k3 ≠ k4) (d35 : k3 ≠ k5) (d36 : k3 ≠ k6) (d45 : k4 ≠ k5) (d46 : k4 ≠ k6) (d56 : k5 ≠ k6)
    (h : Bad V k0 k4 k5 k2 k6 k0 k1 k2 k3) : False := by
  have z := R.play k4 h d04 (by simp)
  simp only [Equiv.swap_apply_left, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne d05.symm d45.symm, Equiv.swap_apply_of_ne_of_ne d02.symm d24, Equiv.swap_apply_of_ne_of_ne d06.symm d46.symm] at z
  rcases z with ⟨g,hf⟩ | g
  · exact win40526 R d01 d02 d03 d04 d05 d06 d12 d13 d14 d15 d16 d23 d24 d25 d26 d34 d35 d36 d45 d46 d56 g
  · exact win40526 R d01 d02 d03 d04 d05 d06 d12 d13 d14 d15 d16 d23 d24 d25 d26 d34 d35 d36 d45 d46 d56 g

private theorem win40450 (R : Rules V D) {k0 k1 k2 k3 k4 k5 : Fin D}
    (d01 : k0 ≠ k1) (d02 : k0 ≠ k2) (d03 : k0 ≠ k3) (d04 : k0 ≠ k4) (d05 : k0 ≠ k5) (d12 : k1 ≠ k2) (d13 : k1 ≠ k3) (d14 : k1 ≠ k4) (d15 : k1 ≠ k5) (d23 : k2 ≠ k3) (d24 : k2 ≠ k4) (d25 : k2 ≠ k5) (d34 : k3 ≠ k4) (d35 : k3 ≠ k5) (d45 : k4 ≠ k5)
    (h : Bad V k4 k0 k4 k5 k0 k0 k1 k2 k3) : False := by
  have z := R.play k2 h d24.symm (by simp)
  simp only [Equiv.swap_apply_left, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne d04 d02, Equiv.swap_apply_of_ne_of_ne d45.symm d25.symm] at z
  rcases z with ⟨g,hf⟩ | g
  · exact win02425 R d23 d02.symm d12.symm d24 d25 d03.symm d13.symm d34 d35 d01 d04 d05 d14 d15 d45 g.rev
  · exact win02024 R d23 d02.symm d12.symm d25 d03.symm d13.symm d35 d01 d05 d15 g.rev

private theorem win40540 (R : Rules V D) {k0 k1 k2 k3 k4 k5 : Fin D}
    (d01 : k0 ≠ k1) (d02 : k0 ≠ k2) (d03 : k0 ≠ k3) (d04 : k0 ≠ k4) (d05 : k0 ≠ k5) (d12 : k1 ≠ k2) (d13 : k1 ≠ k3) (d14 : k1 ≠ k4) (d15 : k1 ≠ k5) (d23 : k2 ≠ k3) (d24 : k2 ≠ k4) (d25 : k2 ≠ k5) (d34 : k3 ≠ k4) (d35 : k3 ≠ k5) (d45 : k4 ≠ k5)
    (h : Bad V k4 k0 k5 k4 k0 k0 k1 k2 k3) : False := by
  have z := R.play k2 h d24.symm (by simp)
  simp only [Equiv.swap_apply_left, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne d04 d02, Equiv.swap_apply_of_ne_of_ne d45.symm d25.symm] at z
  rcases z with ⟨g,hf⟩ | g
  · exact win02425 R d23 d02.symm d12.symm d25 d24 d03.symm d13.symm d35 d34 d01 d05 d04 d15 d14 d45.symm g.rev
  · exact win02420 R d23 d02.symm d12.symm d25 d03.symm d13.symm d35 d01 d05 d15 g.rev

private theorem win40560 (R : Rules V D) {k0 k1 k2 k3 k4 k5 k6 : Fin D}
    (d01 : k0 ≠ k1) (d02 : k0 ≠ k2) (d03 : k0 ≠ k3) (d04 : k0 ≠ k4) (d05 : k0 ≠ k5) (d06 : k0 ≠ k6) (d12 : k1 ≠ k2) (d13 : k1 ≠ k3) (d14 : k1 ≠ k4) (d15 : k1 ≠ k5) (d16 : k1 ≠ k6) (d23 : k2 ≠ k3) (d24 : k2 ≠ k4) (d25 : k2 ≠ k5) (d26 : k2 ≠ k6) (d34 : k3 ≠ k4) (d35 : k3 ≠ k5) (d36 : k3 ≠ k6) (d45 : k4 ≠ k5) (d46 : k4 ≠ k6) (d56 : k5 ≠ k6)
    (h : Bad V k4 k0 k5 k6 k0 k0 k1 k2 k3) : False := by
  have z := R.play k2 h d24.symm (by simp)
  simp only [Equiv.swap_apply_left, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne d04 d02, Equiv.swap_apply_of_ne_of_ne d45.symm d25.symm, Equiv.swap_apply_of_ne_of_ne d46.symm d26.symm] at z
  rcases z with ⟨g,hf⟩ | g
  · exact win02425 R d23 d02.symm d12.symm d25 d26 d03.symm d13.symm d35 d36 d01 d05 d06 d15 d16 d56 g.rev
  · exact win02425 R d23 d02.symm d12.symm d25 d26 d03.symm d13.symm d35 d36 d01 d05 d06 d15 d16 d56 g.rev

private theorem win45425 (R : Rules V D) {k0 k1 k2 k3 k4 k5 : Fin D}
    (d01 : k0 ≠ k1) (d02 : k0 ≠ k2) (d03 : k0 ≠ k3) (d04 : k0 ≠ k4) (d05 : k0 ≠ k5) (d12 : k1 ≠ k2) (d13 : k1 ≠ k3) (d14 : k1 ≠ k4) (d15 : k1 ≠ k5) (d23 : k2 ≠ k3) (d24 : k2 ≠ k4) (d25 : k2 ≠ k5) (d34 : k3 ≠ k4) (d35 : k3 ≠ k5) (d45 : k4 ≠ k5)
    (h : Bad V k4 k5 k4 k2 k5 k0 k1 k2 k3) : False := by
  have z := R.play k0 h d04.symm (by simp)
  simp only [Equiv.swap_apply_left, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne d45.symm d05.symm, Equiv.swap_apply_of_ne_of_ne d24 d02.symm] at z
  rcases z with ⟨g,hf⟩ | g
  · exact win04524 R d01 d02 d03 d05 d04 d12 d13 d15 d14 d23 d25 d24 d35 d34 d45.symm g
  · exact win04024 R d01 d02 d03 d05 d12 d13 d15 d23 d25 d35 g

private theorem win45426 (R : Rules V D) {k0 k1 k2 k3 k4 k5 k6 : Fin D}
    (d01 : k0 ≠ k1) (d02 : k0 ≠ k2) (d03 : k0 ≠ k3) (d04 : k0 ≠ k4) (d05 : k0 ≠ k5) (d06 : k0 ≠ k6) (d12 : k1 ≠ k2) (d13 : k1 ≠ k3) (d14 : k1 ≠ k4) (d15 : k1 ≠ k5) (d16 : k1 ≠ k6) (d23 : k2 ≠ k3) (d24 : k2 ≠ k4) (d25 : k2 ≠ k5) (d26 : k2 ≠ k6) (d34 : k3 ≠ k4) (d35 : k3 ≠ k5) (d36 : k3 ≠ k6) (d45 : k4 ≠ k5) (d46 : k4 ≠ k6) (d56 : k5 ≠ k6)
    (h : Bad V k4 k5 k4 k2 k6 k0 k1 k2 k3) : False := by
  have z := R.play k0 h d04.symm (by simp)
  simp only [Equiv.swap_apply_left, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne d45.symm d05.symm, Equiv.swap_apply_of_ne_of_ne d24 d02.symm, Equiv.swap_apply_of_ne_of_ne d46.symm d06.symm] at z
  rcases z with ⟨g,hf⟩ | g
  · exact win04526 R d01 d02 d03 d05 d04 d06 d12 d13 d15 d14 d16 d23 d25 d24 d26 d35 d34 d36 d45.symm d56 d46 g
  · exact win04025 R d01 d02 d03 d05 d06 d12 d13 d15 d16 d23 d25 d26 d35 d36 d56 g

private theorem win45624 (R : Rules V D) {k0 k1 k2 k3 k4 k5 k6 : Fin D}
    (d01 : k0 ≠ k1) (d02 : k0 ≠ k2) (d03 : k0 ≠ k3) (d04 : k0 ≠ k4) (d05 : k0 ≠ k5) (d06 : k0 ≠ k6) (d12 : k1 ≠ k2) (d13 : k1 ≠ k3) (d14 : k1 ≠ k4) (d15 : k1 ≠ k5) (d16 : k1 ≠ k6) (d23 : k2 ≠ k3) (d24 : k2 ≠ k4) (d25 : k2 ≠ k5) (d26 : k2 ≠ k6) (d34 : k3 ≠ k4) (d35 : k3 ≠ k5) (d36 : k3 ≠ k6) (d45 : k4 ≠ k5) (d46 : k4 ≠ k6) (d56 : k5 ≠ k6)
    (h : Bad V k4 k5 k6 k2 k4 k0 k1 k2 k3) : False := by
  have z := R.play k0 h d04.symm (by simp)
  simp only [Equiv.swap_apply_left, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne d45.symm d05.symm, Equiv.swap_apply_of_ne_of_ne d46.symm d06.symm, Equiv.swap_apply_of_ne_of_ne d24 d02.symm] at z
  rcases z with ⟨g,hf⟩ | g
  · exact win04526 R d01 d02 d03 d05 d06 d04 d12 d13 d15 d16 d14 d23 d25 d26 d24 d35 d36 d34 d56 d45.symm d46.symm g
  · exact win04520 R d01 d02 d03 d05 d06 d12 d13 d15 d16 d23 d25 d26 d35 d36 d56 g

private theorem win45625 (R : Rules V D) {k0 k1 k2 k3 k4 k5 k6 : Fin D}
    (d01 : k0 ≠ k1) (d02 : k0 ≠ k2) (d03 : k0 ≠ k3) (d04 : k0 ≠ k4) (d05 : k0 ≠ k5) (d06 : k0 ≠ k6) (d12 : k1 ≠ k2) (d13 : k1 ≠ k3) (d14 : k1 ≠ k4) (d15 : k1 ≠ k5) (d16 : k1 ≠ k6) (d23 : k2 ≠ k3) (d24 : k2 ≠ k4) (d25 : k2 ≠ k5) (d26 : k2 ≠ k6) (d34 : k3 ≠ k4) (d35 : k3 ≠ k5) (d36 : k3 ≠ k6) (d45 : k4 ≠ k5) (d46 : k4 ≠ k6) (d56 : k5 ≠ k6)
    (h : Bad V k4 k5 k6 k2 k5 k0 k1 k2 k3) : False := by
  have z := R.play k0 h d04.symm (by simp)
  simp only [Equiv.swap_apply_left, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne d45.symm d05.symm, Equiv.swap_apply_of_ne_of_ne d46.symm d06.symm, Equiv.swap_apply_of_ne_of_ne d24 d02.symm] at z
  rcases z with ⟨g,hf⟩ | g
  · exact win04524 R d01 d02 d03 d05 d06 d12 d13 d15 d16 d23 d25 d26 d35 d36 d56 g
  · exact win04524 R d01 d02 d03 d05 d06 d12 d13 d15 d16 d23 d25 d26 d35 d36 d56 g

private theorem win45627 (R : Rules V D) {k0 k1 k2 k3 k4 k5 k6 k7 : Fin D}
    (d01 : k0 ≠ k1) (d02 : k0 ≠ k2) (d03 : k0 ≠ k3) (d04 : k0 ≠ k4) (d05 : k0 ≠ k5) (d06 : k0 ≠ k6) (d07 : k0 ≠ k7) (d12 : k1 ≠ k2) (d13 : k1 ≠ k3) (d14 : k1 ≠ k4) (d15 : k1 ≠ k5) (d16 : k1 ≠ k6) (d17 : k1 ≠ k7) (d23 : k2 ≠ k3) (d24 : k2 ≠ k4) (d25 : k2 ≠ k5) (d26 : k2 ≠ k6) (d27 : k2 ≠ k7) (d34 : k3 ≠ k4) (d35 : k3 ≠ k5) (d36 : k3 ≠ k6) (d37 : k3 ≠ k7) (d45 : k4 ≠ k5) (d46 : k4 ≠ k6) (d47 : k4 ≠ k7) (d56 : k5 ≠ k6) (d57 : k5 ≠ k7) (d67 : k6 ≠ k7)
    (h : Bad V k4 k5 k6 k2 k7 k0 k1 k2 k3) : False := by
  have z := R.play k0 h d04.symm (by simp)
  simp only [Equiv.swap_apply_left, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne d45.symm d05.symm, Equiv.swap_apply_of_ne_of_ne d46.symm d06.symm, Equiv.swap_apply_of_ne_of_ne d24 d02.symm, Equiv.swap_apply_of_ne_of_ne d47.symm d07.symm] at z
  rcases z with ⟨g,hf⟩ | g
  · exact win04526 R d01 d02 d03 d05 d06 d07 d12 d13 d15 d16 d17 d23 d25 d26 d27 d35 d36 d37 d56 d57 d67 g
  · exact win04526 R d01 d02 d03 d05 d06 d07 d12 d13 d15 d16 d17 d23 d25 d26 d27 d35 d36 d37 d56 d57 d67 g

private theorem win01451 (R : Rules V D) {k0 k1 k2 k3 k4 k5 : Fin D}
    (d01 : k0 ≠ k1) (d02 : k0 ≠ k2) (d03 : k0 ≠ k3) (d04 : k0 ≠ k4) (d05 : k0 ≠ k5) (d12 : k1 ≠ k2) (d13 : k1 ≠ k3) (d14 : k1 ≠ k4) (d15 : k1 ≠ k5) (d23 : k2 ≠ k3) (d24 : k2 ≠ k4) (d25 : k2 ≠ k5) (d34 : k3 ≠ k4) (d35 : k3 ≠ k5) (d45 : k4 ≠ k5)
    (h : Bad V k0 k1 k4 k5 k1 k0 k1 k2 k3) : False := by
  have z := R.play k2 h d02 (by simp)
  simp only [Equiv.swap_apply_left, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne d01.symm d12, Equiv.swap_apply_of_ne_of_ne d04.symm d24.symm, Equiv.swap_apply_of_ne_of_ne d05.symm d25.symm] at z
  rcases z with ⟨g,hf⟩ | g
  · exact win02425 R d23 d12.symm d02.symm d24 d25 d13.symm d03.symm d34 d35 d01.symm d14 d15 d04 d05 d45 g.rev.flipU
  · exact win02425 R d23 d12.symm d02.symm d24 d25 d13.symm d03.symm d34 d35 d01.symm d14 d15 d04 d05 d45 g.rev.flipU

private theorem win04540 (R : Rules V D) {k0 k1 k2 k3 k4 k5 : Fin D}
    (d01 : k0 ≠ k1) (d02 : k0 ≠ k2) (d03 : k0 ≠ k3) (d04 : k0 ≠ k4) (d05 : k0 ≠ k5) (d12 : k1 ≠ k2) (d13 : k1 ≠ k3) (d14 : k1 ≠ k4) (d15 : k1 ≠ k5) (d23 : k2 ≠ k3) (d24 : k2 ≠ k4) (d25 : k2 ≠ k5) (d34 : k3 ≠ k4) (d35 : k3 ≠ k5) (d45 : k4 ≠ k5)
    (h : Bad V k0 k4 k5 k4 k0 k0 k1 k2 k3) : False := by
  have z := R.play k2 h d02 (by simp)
  simp only [Equiv.swap_apply_left, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne d04.symm d24.symm, Equiv.swap_apply_of_ne_of_ne d05.symm d25.symm] at z
  rcases z with ⟨g,hf⟩ | g
  · exact win04524 R d23 d02.symm d12.symm d24 d25 d03.symm d13.symm d34 d35 d01 d04 d05 d14 d15 d45 g.rev
  · exact g.legal.2.2.2.2.2.2.2.1 rfl

private theorem win04541 (R : Rules V D) {k0 k1 k2 k3 k4 k5 : Fin D}
    (d01 : k0 ≠ k1) (d02 : k0 ≠ k2) (d03 : k0 ≠ k3) (d04 : k0 ≠ k4) (d05 : k0 ≠ k5) (d12 : k1 ≠ k2) (d13 : k1 ≠ k3) (d14 : k1 ≠ k4) (d15 : k1 ≠ k5) (d23 : k2 ≠ k3) (d24 : k2 ≠ k4) (d25 : k2 ≠ k5) (d34 : k3 ≠ k4) (d35 : k3 ≠ k5) (d45 : k4 ≠ k5)
    (h : Bad V k0 k4 k5 k4 k1 k0 k1 k2 k3) : False := by
  have z := R.play k2 h d02 (by simp)
  simp only [Equiv.swap_apply_left, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne d04.symm d24.symm, Equiv.swap_apply_of_ne_of_ne d05.symm d25.symm, Equiv.swap_apply_of_ne_of_ne d01.symm d12] at z
  rcases z with ⟨g,hf⟩ | g
  · exact win04524 R d23 d12.symm d02.symm d24 d25 d13.symm d03.symm d34 d35 d01.symm d14 d15 d04 d05 d45 g.rev.flipU
  · exact win04524 R d23 d12.symm d02.symm d24 d25 d13.symm d03.symm d34 d35 d01.symm d14 d15 d04 d05 d45 g.rev.flipU

private theorem win04560 (R : Rules V D) {k0 k1 k2 k3 k4 k5 k6 : Fin D}
    (d01 : k0 ≠ k1) (d02 : k0 ≠ k2) (d03 : k0 ≠ k3) (d04 : k0 ≠ k4) (d05 : k0 ≠ k5) (d06 : k0 ≠ k6) (d12 : k1 ≠ k2) (d13 : k1 ≠ k3) (d14 : k1 ≠ k4) (d15 : k1 ≠ k5) (d16 : k1 ≠ k6) (d23 : k2 ≠ k3) (d24 : k2 ≠ k4) (d25 : k2 ≠ k5) (d26 : k2 ≠ k6) (d34 : k3 ≠ k4) (d35 : k3 ≠ k5) (d36 : k3 ≠ k6) (d45 : k4 ≠ k5) (d46 : k4 ≠ k6) (d56 : k5 ≠ k6)
    (h : Bad V k0 k4 k5 k6 k0 k0 k1 k2 k3) : False := by
  have z := R.play k2 h d02 (by simp)
  simp only [Equiv.swap_apply_left, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne d04.symm d24.symm, Equiv.swap_apply_of_ne_of_ne d05.symm d25.symm, Equiv.swap_apply_of_ne_of_ne d06.symm d26.symm] at z
  rcases z with ⟨g,hf⟩ | g
  · exact win04526 R d23 d02.symm d12.symm d24 d25 d26 d03.symm d13.symm d34 d35 d36 d01 d04 d05 d06 d14 d15 d16 d45 d46 d56 g.rev
  · exact g.legal.2.2.2.2.2.2.2.1 rfl

private theorem win04561 (R : Rules V D) {k0 k1 k2 k3 k4 k5 k6 : Fin D}
    (d01 : k0 ≠ k1) (d02 : k0 ≠ k2) (d03 : k0 ≠ k3) (d04 : k0 ≠ k4) (d05 : k0 ≠ k5) (d06 : k0 ≠ k6) (d12 : k1 ≠ k2) (d13 : k1 ≠ k3) (d14 : k1 ≠ k4) (d15 : k1 ≠ k5) (d16 : k1 ≠ k6) (d23 : k2 ≠ k3) (d24 : k2 ≠ k4) (d25 : k2 ≠ k5) (d26 : k2 ≠ k6) (d34 : k3 ≠ k4) (d35 : k3 ≠ k5) (d36 : k3 ≠ k6) (d45 : k4 ≠ k5) (d46 : k4 ≠ k6) (d56 : k5 ≠ k6)
    (h : Bad V k0 k4 k5 k6 k1 k0 k1 k2 k3) : False := by
  have z := R.play k2 h d02 (by simp)
  simp only [Equiv.swap_apply_left, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne d04.symm d24.symm, Equiv.swap_apply_of_ne_of_ne d05.symm d25.symm, Equiv.swap_apply_of_ne_of_ne d06.symm d26.symm, Equiv.swap_apply_of_ne_of_ne d01.symm d12] at z
  rcases z with ⟨g,hf⟩ | g
  · exact win04526 R d23 d12.symm d02.symm d24 d25 d26 d13.symm d03.symm d34 d35 d36 d01.symm d14 d15 d16 d04 d05 d06 d45 d46 d56 g.rev.flipU
  · exact win04526 R d23 d12.symm d02.symm d24 d25 d26 d13.symm d03.symm d34 d35 d36 d01.symm d14 d15 d16 d04 d05 d06 d45 d46 d56 g.rev.flipU

private theorem win45054 (R : Rules V D) {k0 k1 k2 k3 k4 k5 : Fin D}
    (d01 : k0 ≠ k1) (d02 : k0 ≠ k2) (d03 : k0 ≠ k3) (d04 : k0 ≠ k4) (d05 : k0 ≠ k5) (d12 : k1 ≠ k2) (d13 : k1 ≠ k3) (d14 : k1 ≠ k4) (d15 : k1 ≠ k5) (d23 : k2 ≠ k3) (d24 : k2 ≠ k4) (d25 : k2 ≠ k5) (d34 : k3 ≠ k4) (d35 : k3 ≠ k5) (d45 : k4 ≠ k5)
    (h : Bad V k4 k5 k0 k5 k4 k0 k1 k2 k3) : False := by
  have z := R.play k0 h d04.symm (by simp)
  simp only [Equiv.swap_apply_left, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne d45.symm d05.symm] at z
  rcases z with ⟨g,hf⟩ | g
  · exact win04045 R d01 d02 d03 d05 d04 d12 d13 d15 d14 d23 d25 d24 d35 d34 d45.symm g
  · exact win04540 R d01 d02 d03 d05 d04 d12 d13 d15 d14 d23 d25 d24 d35 d34 d45.symm g

private theorem win04054 (R : Rules V D) {k0 k1 k2 k3 k4 k5 : Fin D}
    (d01 : k0 ≠ k1) (d02 : k0 ≠ k2) (d03 : k0 ≠ k3) (d04 : k0 ≠ k4) (d05 : k0 ≠ k5) (d12 : k1 ≠ k2) (d13 : k1 ≠ k3) (d14 : k1 ≠ k4) (d15 : k1 ≠ k5) (d23 : k2 ≠ k3) (d24 : k2 ≠ k4) (d25 : k2 ≠ k5) (d34 : k3 ≠ k4) (d35 : k3 ≠ k5) (d45 : k4 ≠ k5)
    (h : Bad V k0 k4 k0 k5 k4 k0 k1 k2 k3) : False := by
  have z := R.play k4 h d04 (by simp)
  simp only [Equiv.swap_apply_left, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne d05.symm d45.symm] at z
  rcases z with ⟨g,hf⟩ | g
  · exact hf ⟨trivial,trivial⟩
  · exact win40450 R d01 d02 d03 d04 d05 d12 d13 d14 d15 d23 d24 d25 d34 d35 d45 g

private theorem win45045 (R : Rules V D) {k0 k1 k2 k3 k4 k5 : Fin D}
    (d01 : k0 ≠ k1) (d02 : k0 ≠ k2) (d03 : k0 ≠ k3) (d04 : k0 ≠ k4) (d05 : k0 ≠ k5) (d12 : k1 ≠ k2) (d13 : k1 ≠ k3) (d14 : k1 ≠ k4) (d15 : k1 ≠ k5) (d23 : k2 ≠ k3) (d24 : k2 ≠ k4) (d25 : k2 ≠ k5) (d34 : k3 ≠ k4) (d35 : k3 ≠ k5) (d45 : k4 ≠ k5)
    (h : Bad V k4 k5 k0 k4 k5 k0 k1 k2 k3) : False := by
  have z := R.play k0 h d04.symm (by simp)
  simp only [Equiv.swap_apply_left, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne d45.symm d05.symm] at z
  rcases z with ⟨g,hf⟩ | g
  · exact win04054 R d01 d02 d03 d05 d04 d12 d13 d15 d14 d23 d25 d24 d35 d34 d45.symm g
  · exact g.legal.2.2.2.2.2.1 rfl

private theorem win04145 (R : Rules V D) {k0 k1 k2 k3 k4 k5 : Fin D}
    (d01 : k0 ≠ k1) (d02 : k0 ≠ k2) (d03 : k0 ≠ k3) (d04 : k0 ≠ k4) (d05 : k0 ≠ k5) (d12 : k1 ≠ k2) (d13 : k1 ≠ k3) (d14 : k1 ≠ k4) (d15 : k1 ≠ k5) (d23 : k2 ≠ k3) (d24 : k2 ≠ k4) (d25 : k2 ≠ k5) (d34 : k3 ≠ k4) (d35 : k3 ≠ k5) (d45 : k4 ≠ k5)
    (h : Bad V k0 k4 k1 k4 k5 k0 k1 k2 k3) : False := by
  have z := R.play k5 h d05 (by simp)
  simp only [Equiv.swap_apply_left, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne d04.symm d45, Equiv.swap_apply_of_ne_of_ne d01.symm d15] at z
  rcases z with ⟨g,hf⟩ | g
  · exact win45054 R d01.symm d12 d13 d15 d14 d02 d03 d05 d04 d23 d25 d24 d35 d34 d45.symm g.flipT
  · exact win45051 R d01.symm d12 d13 d15 d14 d02 d03 d05 d04 d23 d25 d24 d35 d34 d45.symm g.flipT

private theorem win04254 (R : Rules V D) {k0 k1 k2 k3 k4 k5 : Fin D}
    (d01 : k0 ≠ k1) (d02 : k0 ≠ k2) (d03 : k0 ≠ k3) (d04 : k0 ≠ k4) (d05 : k0 ≠ k5) (d12 : k1 ≠ k2) (d13 : k1 ≠ k3) (d14 : k1 ≠ k4) (d15 : k1 ≠ k5) (d23 : k2 ≠ k3) (d24 : k2 ≠ k4) (d25 : k2 ≠ k5) (d34 : k3 ≠ k4) (d35 : k3 ≠ k5) (d45 : k4 ≠ k5)
    (h : Bad V k0 k4 k2 k5 k4 k0 k1 k2 k3) : False := by
  have z := R.play k5 h d05 (by simp)
  simp only [Equiv.swap_apply_left, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne d04.symm d45, Equiv.swap_apply_of_ne_of_ne d02.symm d25] at z
  rcases z with ⟨g,hf⟩ | g
  · exact win45054 R d23 d02.symm d12.symm d25 d24 d03.symm d13.symm d35 d34 d01 d05 d04 d15 d14 d45.symm g.rev
  · exact g.legal.2.2.2.2.2.1 rfl

private theorem win40145 (R : Rules V D) {k0 k1 k2 k3 k4 k5 : Fin D}
    (d01 : k0 ≠ k1) (d02 : k0 ≠ k2) (d03 : k0 ≠ k3) (d04 : k0 ≠ k4) (d05 : k0 ≠ k5) (d12 : k1 ≠ k2) (d13 : k1 ≠ k3) (d14 : k1 ≠ k4) (d15 : k1 ≠ k5) (d23 : k2 ≠ k3) (d24 : k2 ≠ k4) (d25 : k2 ≠ k5) (d34 : k3 ≠ k4) (d35 : k3 ≠ k5) (d45 : k4 ≠ k5)
    (h : Bad V k4 k0 k1 k4 k5 k0 k1 k2 k3) : False := by
  have z := R.play k0 h d04.symm (by simp)
  simp only [Equiv.swap_apply_left, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne d14 d01.symm, Equiv.swap_apply_of_ne_of_ne d45.symm d05.symm] at z
  rcases z with ⟨g,hf⟩ | g
  · exact win04145 R d01 d02 d03 d04 d05 d12 d13 d14 d15 d23 d24 d25 d34 d35 d45 g
  · exact g.legal.2.2.2.2.2.1 rfl

private theorem win40254 (R : Rules V D) {k0 k1 k2 k3 k4 k5 : Fin D}
    (d01 : k0 ≠ k1) (d02 : k0 ≠ k2) (d03 : k0 ≠ k3) (d04 : k0 ≠ k4) (d05 : k0 ≠ k5) (d12 : k1 ≠ k2) (d13 : k1 ≠ k3) (d14 : k1 ≠ k4) (d15 : k1 ≠ k5) (d23 : k2 ≠ k3) (d24 : k2 ≠ k4) (d25 : k2 ≠ k5) (d34 : k3 ≠ k4) (d35 : k3 ≠ k5) (d45 : k4 ≠ k5)
    (h : Bad V k4 k0 k2 k5 k4 k0 k1 k2 k3) : False := by
  have z := R.play k0 h d04.symm (by simp)
  simp only [Equiv.swap_apply_left, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne d24 d02.symm, Equiv.swap_apply_of_ne_of_ne d45.symm d05.symm] at z
  rcases z with ⟨g,hf⟩ | g
  · exact win04254 R d01 d02 d03 d04 d05 d12 d13 d14 d15 d23 d24 d25 d34 d35 d45 g
  · exact win04250 R d01 d02 d03 d04 d05 d12 d13 d14 d15 d23 d24 d25 d34 d35 d45 g

private theorem win45056 (R : Rules V D) {k0 k1 k2 k3 k4 k5 k6 : Fin D}
    (d01 : k0 ≠ k1) (d02 : k0 ≠ k2) (d03 : k0 ≠ k3) (d04 : k0 ≠ k4) (d05 : k0 ≠ k5) (d06 : k0 ≠ k6) (d12 : k1 ≠ k2) (d13 : k1 ≠ k3) (d14 : k1 ≠ k4) (d15 : k1 ≠ k5) (d16 : k1 ≠ k6) (d23 : k2 ≠ k3) (d24 : k2 ≠ k4) (d25 : k2 ≠ k5) (d26 : k2 ≠ k6) (d34 : k3 ≠ k4) (d35 : k3 ≠ k5) (d36 : k3 ≠ k6) (d45 : k4 ≠ k5) (d46 : k4 ≠ k6) (d56 : k5 ≠ k6)
    (h : Bad V k4 k5 k0 k5 k6 k0 k1 k2 k3) : False := by
  have z := R.play k1 h d14.symm (by simp)
  simp only [Equiv.swap_apply_left, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne d45.symm d15.symm, Equiv.swap_apply_of_ne_of_ne d04 d01, Equiv.swap_apply_of_ne_of_ne d46.symm d16.symm] at z
  rcases z with ⟨g,hf⟩ | g
  · exact win04145 R d01.symm d12 d13 d15 d16 d02 d03 d05 d06 d23 d25 d26 d35 d36 d56 g.flipT
  · exact win04145 R d01.symm d12 d13 d15 d16 d02 d03 d05 d06 d23 d25 d26 d35 d36 d56 g.flipT

private theorem win04154 (R : Rules V D) {k0 k1 k2 k3 k4 k5 : Fin D}
    (d01 : k0 ≠ k1) (d02 : k0 ≠ k2) (d03 : k0 ≠ k3) (d04 : k0 ≠ k4) (d05 : k0 ≠ k5) (d12 : k1 ≠ k2) (d13 : k1 ≠ k3) (d14 : k1 ≠ k4) (d15 : k1 ≠ k5) (d23 : k2 ≠ k3) (d24 : k2 ≠ k4) (d25 : k2 ≠ k5) (d34 : k3 ≠ k4) (d35 : k3 ≠ k5) (d45 : k4 ≠ k5)
    (h : Bad V k0 k4 k1 k5 k4 k0 k1 k2 k3) : False := by
  have z := R.play k5 h d05 (by simp)
  simp only [Equiv.swap_apply_left, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne d04.symm d45, Equiv.swap_apply_of_ne_of_ne d01.symm d15] at z
  rcases z with ⟨g,hf⟩ | g
  · exact win45045 R d01.symm d12 d13 d15 d14 d02 d03 d05 d04 d23 d25 d24 d35 d34 d45.symm g.flipT
  · exact g.legal.2.2.2.2.2.1 rfl

private theorem win04245 (R : Rules V D) {k0 k1 k2 k3 k4 k5 : Fin D}
    (d01 : k0 ≠ k1) (d02 : k0 ≠ k2) (d03 : k0 ≠ k3) (d04 : k0 ≠ k4) (d05 : k0 ≠ k5) (d12 : k1 ≠ k2) (d13 : k1 ≠ k3) (d14 : k1 ≠ k4) (d15 : k1 ≠ k5) (d23 : k2 ≠ k3) (d24 : k2 ≠ k4) (d25 : k2 ≠ k5) (d34 : k3 ≠ k4) (d35 : k3 ≠ k5) (d45 : k4 ≠ k5)
    (h : Bad V k0 k4 k2 k4 k5 k0 k1 k2 k3) : False := by
  have z := R.play k2 h d02 (by simp)
  simp only [Equiv.swap_apply_left, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne d04.symm d24.symm, Equiv.swap_apply_of_ne_of_ne d05.symm d25.symm] at z
  rcases z with ⟨g,hf⟩ | g
  · exact win04054 R d23 d02.symm d12.symm d24 d25 d03.symm d13.symm d34 d35 d01 d04 d05 d14 d15 d45 g.rev
  · exact win04254 R d23 d02.symm d12.symm d24 d25 d03.symm d13.symm d34 d35 d01 d04 d05 d14 d15 d45 g.rev

private theorem win40154 (R : Rules V D) {k0 k1 k2 k3 k4 k5 : Fin D}
    (d01 : k0 ≠ k1) (d02 : k0 ≠ k2) (d03 : k0 ≠ k3) (d04 : k0 ≠ k4) (d05 : k0 ≠ k5) (d12 : k1 ≠ k2) (d13 : k1 ≠ k3) (d14 : k1 ≠ k4) (d15 : k1 ≠ k5) (d23 : k2 ≠ k3) (d24 : k2 ≠ k4) (d25 : k2 ≠ k5) (d34 : k3 ≠ k4) (d35 : k3 ≠ k5) (d45 : k4 ≠ k5)
    (h : Bad V k4 k0 k1 k5 k4 k0 k1 k2 k3) : False := by
  have z := R.play k0 h d04.symm (by simp)
  simp only [Equiv.swap_apply_left, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne d14 d01.symm, Equiv.swap_apply_of_ne_of_ne d45.symm d05.symm] at z
  rcases z with ⟨g,hf⟩ | g
  · exact win04154 R d01 d02 d03 d04 d05 d12 d13 d14 d15 d23 d24 d25 d34 d35 d45 g
  · exact win04150 R d01 d02 d03 d04 d05 d12 d13 d14 d15 d23 d24 d25 d34 d35 d45 g

private theorem win40245 (R : Rules V D) {k0 k1 k2 k3 k4 k5 : Fin D}
    (d01 : k0 ≠ k1) (d02 : k0 ≠ k2) (d03 : k0 ≠ k3) (d04 : k0 ≠ k4) (d05 : k0 ≠ k5) (d12 : k1 ≠ k2) (d13 : k1 ≠ k3) (d14 : k1 ≠ k4) (d15 : k1 ≠ k5) (d23 : k2 ≠ k3) (d24 : k2 ≠ k4) (d25 : k2 ≠ k5) (d34 : k3 ≠ k4) (d35 : k3 ≠ k5) (d45 : k4 ≠ k5)
    (h : Bad V k4 k0 k2 k4 k5 k0 k1 k2 k3) : False := by
  have z := R.play k0 h d04.symm (by simp)
  simp only [Equiv.swap_apply_left, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne d24 d02.symm, Equiv.swap_apply_of_ne_of_ne d45.symm d05.symm] at z
  rcases z with ⟨g,hf⟩ | g
  · exact win04245 R d01 d02 d03 d04 d05 d12 d13 d14 d15 d23 d24 d25 d34 d35 d45 g
  · exact g.legal.2.2.2.2.2.1 rfl

private theorem win45065 (R : Rules V D) {k0 k1 k2 k3 k4 k5 k6 : Fin D}
    (d01 : k0 ≠ k1) (d02 : k0 ≠ k2) (d03 : k0 ≠ k3) (d04 : k0 ≠ k4) (d05 : k0 ≠ k5) (d06 : k0 ≠ k6) (d12 : k1 ≠ k2) (d13 : k1 ≠ k3) (d14 : k1 ≠ k4) (d15 : k1 ≠ k5) (d16 : k1 ≠ k6) (d23 : k2 ≠ k3) (d24 : k2 ≠ k4) (d25 : k2 ≠ k5) (d26 : k2 ≠ k6) (d34 : k3 ≠ k4) (d35 : k3 ≠ k5) (d36 : k3 ≠ k6) (d45 : k4 ≠ k5) (d46 : k4 ≠ k6) (d56 : k5 ≠ k6)
    (h : Bad V k4 k5 k0 k6 k5 k0 k1 k2 k3) : False := by
  have z := R.play k1 h d14.symm (by simp)
  simp only [Equiv.swap_apply_left, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne d45.symm d15.symm, Equiv.swap_apply_of_ne_of_ne d04 d01, Equiv.swap_apply_of_ne_of_ne d46.symm d16.symm] at z
  rcases z with ⟨g,hf⟩ | g
  · exact win04154 R d01.symm d12 d13 d15 d16 d02 d03 d05 d06 d23 d25 d26 d35 d36 d56 g.flipT
  · exact win04154 R d01.symm d12 d13 d15 d16 d02 d03 d05 d06 d23 d25 d26 d35 d36 d56 g.flipT

private theorem win01045 (R : Rules V D) {k0 k1 k2 k3 k4 k5 : Fin D}
    (d01 : k0 ≠ k1) (d02 : k0 ≠ k2) (d03 : k0 ≠ k3) (d04 : k0 ≠ k4) (d05 : k0 ≠ k5) (d12 : k1 ≠ k2) (d13 : k1 ≠ k3) (d14 : k1 ≠ k4) (d15 : k1 ≠ k5) (d23 : k2 ≠ k3) (d24 : k2 ≠ k4) (d25 : k2 ≠ k5) (d34 : k3 ≠ k4) (d35 : k3 ≠ k5) (d45 : k4 ≠ k5)
    (h : Bad V k0 k1 k0 k4 k5 k0 k1 k2 k3) : False := by
  have z := R.play k4 h d04 (by simp)
  simp only [Equiv.swap_apply_left, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne d01.symm d14, Equiv.swap_apply_of_ne_of_ne d05.symm d45.symm] at z
  rcases z with ⟨g,hf⟩ | g
  · exact win40145 R d01.symm d12 d13 d14 d15 d02 d03 d04 d05 d23 d24 d25 d34 d35 d45 g.flipT
  · exact g.legal.2.2.2.2.2.1 rfl

private theorem win01245 (R : Rules V D) {k0 k1 k2 k3 k4 k5 : Fin D}
    (d01 : k0 ≠ k1) (d02 : k0 ≠ k2) (d03 : k0 ≠ k3) (d04 : k0 ≠ k4) (d05 : k0 ≠ k5) (d12 : k1 ≠ k2) (d13 : k1 ≠ k3) (d14 : k1 ≠ k4) (d15 : k1 ≠ k5) (d23 : k2 ≠ k3) (d24 : k2 ≠ k4) (d25 : k2 ≠ k5) (d34 : k3 ≠ k4) (d35 : k3 ≠ k5) (d45 : k4 ≠ k5)
    (h : Bad V k0 k1 k2 k4 k5 k0 k1 k2 k3) : False := by
  have z := R.play k5 h d05 (by simp)
  simp only [Equiv.swap_apply_left, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne d01.symm d15, Equiv.swap_apply_of_ne_of_ne d02.symm d25, Equiv.swap_apply_of_ne_of_ne d04.symm d45] at z
  rcases z with ⟨g,hf⟩ | g
  · exact win40254 R d01.symm d12 d13 d15 d14 d02 d03 d05 d04 d23 d25 d24 d35 d34 d45.symm g.flipT
  · exact win40251 R d01.symm d12 d13 d15 d14 d02 d03 d05 d04 d23 d25 d24 d35 d34 d45.symm g.flipT

private theorem win02045 (R : Rules V D) {k0 k1 k2 k3 k4 k5 : Fin D}
    (d01 : k0 ≠ k1) (d02 : k0 ≠ k2) (d03 : k0 ≠ k3) (d04 : k0 ≠ k4) (d05 : k0 ≠ k5) (d12 : k1 ≠ k2) (d13 : k1 ≠ k3) (d14 : k1 ≠ k4) (d15 : k1 ≠ k5) (d23 : k2 ≠ k3) (d24 : k2 ≠ k4) (d25 : k2 ≠ k5) (d34 : k3 ≠ k4) (d35 : k3 ≠ k5) (d45 : k4 ≠ k5)
    (h : Bad V k0 k2 k0 k4 k5 k0 k1 k2 k3) : False := by
  have z := R.play k4 h d04 (by simp)
  simp only [Equiv.swap_apply_left, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne d02.symm d24, Equiv.swap_apply_of_ne_of_ne d05.symm d45.symm] at z
  rcases z with ⟨g,hf⟩ | g
  · exact win40254 R d23 d02.symm d12.symm d24 d25 d03.symm d13.symm d34 d35 d01 d04 d05 d14 d15 d45 g.rev
  · exact g.legal.2.2.2.2.2.1 rfl

private theorem win02145 (R : Rules V D) {k0 k1 k2 k3 k4 k5 : Fin D}
    (d01 : k0 ≠ k1) (d02 : k0 ≠ k2) (d03 : k0 ≠ k3) (d04 : k0 ≠ k4) (d05 : k0 ≠ k5) (d12 : k1 ≠ k2) (d13 : k1 ≠ k3) (d14 : k1 ≠ k4) (d15 : k1 ≠ k5) (d23 : k2 ≠ k3) (d24 : k2 ≠ k4) (d25 : k2 ≠ k5) (d34 : k3 ≠ k4) (d35 : k3 ≠ k5) (d45 : k4 ≠ k5)
    (h : Bad V k0 k2 k1 k4 k5 k0 k1 k2 k3) : False := by
  have z := R.play k4 h d04 (by simp)
  simp only [Equiv.swap_apply_left, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne d02.symm d24, Equiv.swap_apply_of_ne_of_ne d01.symm d14, Equiv.swap_apply_of_ne_of_ne d05.symm d45.symm] at z
  rcases z with ⟨g,hf⟩ | g
  · exact win40254 R d23 d12.symm d02.symm d24 d25 d13.symm d03.symm d34 d35 d01.symm d14 d15 d04 d05 d45 g.rev.flipU
  · exact g.legal.2.2.2.2.2.1 rfl

private theorem win02345 (R : Rules V D) {k0 k1 k2 k3 k4 k5 : Fin D}
    (d01 : k0 ≠ k1) (d02 : k0 ≠ k2) (d03 : k0 ≠ k3) (d04 : k0 ≠ k4) (d05 : k0 ≠ k5) (d12 : k1 ≠ k2) (d13 : k1 ≠ k3) (d14 : k1 ≠ k4) (d15 : k1 ≠ k5) (d23 : k2 ≠ k3) (d24 : k2 ≠ k4) (d25 : k2 ≠ k5) (d34 : k3 ≠ k4) (d35 : k3 ≠ k5) (d45 : k4 ≠ k5)
    (h : Bad V k0 k2 k3 k4 k5 k0 k1 k2 k3) : False := by
  have z := R.play k5 h d05 (by simp)
  simp only [Equiv.swap_apply_left, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne d02.symm d25, Equiv.swap_apply_of_ne_of_ne d03.symm d35, Equiv.swap_apply_of_ne_of_ne d04.symm d45] at z
  rcases z with ⟨g,hf⟩ | g
  · exact win40145 R d23 d02.symm d12.symm d25 d24 d03.symm d13.symm d35 d34 d01 d05 d04 d15 d14 d45.symm g.rev
  · exact win40125 R d23 d02.symm d12.symm d25 d24 d03.symm d13.symm d35 d34 d01 d05 d04 d15 d14 d45.symm g.rev

private theorem win40156 (R : Rules V D) {k0 k1 k2 k3 k4 k5 k6 : Fin D}
    (d01 : k0 ≠ k1) (d02 : k0 ≠ k2) (d03 : k0 ≠ k3) (d04 : k0 ≠ k4) (d05 : k0 ≠ k5) (d06 : k0 ≠ k6) (d12 : k1 ≠ k2) (d13 : k1 ≠ k3) (d14 : k1 ≠ k4) (d15 : k1 ≠ k5) (d16 : k1 ≠ k6) (d23 : k2 ≠ k3) (d24 : k2 ≠ k4) (d25 : k2 ≠ k5) (d26 : k2 ≠ k6) (d34 : k3 ≠ k4) (d35 : k3 ≠ k5) (d36 : k3 ≠ k6) (d45 : k4 ≠ k5) (d46 : k4 ≠ k6) (d56 : k5 ≠ k6)
    (h : Bad V k4 k0 k1 k5 k6 k0 k1 k2 k3) : False := by
  have z := R.play k2 h d24.symm (by simp)
  simp only [Equiv.swap_apply_left, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne d04 d02, Equiv.swap_apply_of_ne_of_ne d14 d12, Equiv.swap_apply_of_ne_of_ne d45.symm d25.symm, Equiv.swap_apply_of_ne_of_ne d46.symm d26.symm] at z
  rcases z with ⟨g,hf⟩ | g
  · exact win02345 R d23 d02.symm d12.symm d26 d25 d03.symm d13.symm d36 d35 d01 d06 d05 d16 d15 d56.symm g.rev
  · exact win02345 R d23 d02.symm d12.symm d26 d25 d03.symm d13.symm d36 d35 d01 d06 d05 d16 d15 d56.symm g.rev

private theorem win40256 (R : Rules V D) {k0 k1 k2 k3 k4 k5 k6 : Fin D}
    (d01 : k0 ≠ k1) (d02 : k0 ≠ k2) (d03 : k0 ≠ k3) (d04 : k0 ≠ k4) (d05 : k0 ≠ k5) (d06 : k0 ≠ k6) (d12 : k1 ≠ k2) (d13 : k1 ≠ k3) (d14 : k1 ≠ k4) (d15 : k1 ≠ k5) (d16 : k1 ≠ k6) (d23 : k2 ≠ k3) (d24 : k2 ≠ k4) (d25 : k2 ≠ k5) (d26 : k2 ≠ k6) (d34 : k3 ≠ k4) (d35 : k3 ≠ k5) (d36 : k3 ≠ k6) (d45 : k4 ≠ k5) (d46 : k4 ≠ k6) (d56 : k5 ≠ k6)
    (h : Bad V k4 k0 k2 k5 k6 k0 k1 k2 k3) : False := by
  have z := R.play k1 h d14.symm (by simp)
  simp only [Equiv.swap_apply_left, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne d04 d01, Equiv.swap_apply_of_ne_of_ne d24 d12.symm, Equiv.swap_apply_of_ne_of_ne d45.symm d15.symm, Equiv.swap_apply_of_ne_of_ne d46.symm d16.symm] at z
  rcases z with ⟨g,hf⟩ | g
  · exact win01245 R d01.symm d12 d13 d15 d16 d02 d03 d05 d06 d23 d25 d26 d35 d36 d56 g.flipT
  · exact win01245 R d01.symm d12 d13 d15 d16 d02 d03 d05 d06 d23 d25 d26 d35 d36 d56 g.flipT

private theorem win04156 (R : Rules V D) {k0 k1 k2 k3 k4 k5 k6 : Fin D}
    (d01 : k0 ≠ k1) (d02 : k0 ≠ k2) (d03 : k0 ≠ k3) (d04 : k0 ≠ k4) (d05 : k0 ≠ k5) (d06 : k0 ≠ k6) (d12 : k1 ≠ k2) (d13 : k1 ≠ k3) (d14 : k1 ≠ k4) (d15 : k1 ≠ k5) (d16 : k1 ≠ k6) (d23 : k2 ≠ k3) (d24 : k2 ≠ k4) (d25 : k2 ≠ k5) (d26 : k2 ≠ k6) (d34 : k3 ≠ k4) (d35 : k3 ≠ k5) (d36 : k3 ≠ k6) (d45 : k4 ≠ k5) (d46 : k4 ≠ k6) (d56 : k5 ≠ k6)
    (h : Bad V k0 k4 k1 k5 k6 k0 k1 k2 k3) : False := by
  have z := R.play k4 h d04 (by simp)
  simp only [Equiv.swap_apply_left, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne d01.symm d14, Equiv.swap_apply_of_ne_of_ne d05.symm d45.symm, Equiv.swap_apply_of_ne_of_ne d06.symm d46.symm] at z
  rcases z with ⟨g,hf⟩ | g
  · exact win40156 R d01 d02 d03 d04 d05 d06 d12 d13 d14 d15 d16 d23 d24 d25 d26 d34 d35 d36 d45 d46 d56 g
  · exact win40156 R d01 d02 d03 d04 d05 d06 d12 d13 d14 d15 d16 d23 d24 d25 d26 d34 d35 d36 d45 d46 d56 g

private theorem win04256 (R : Rules V D) {k0 k1 k2 k3 k4 k5 k6 : Fin D}
    (d01 : k0 ≠ k1) (d02 : k0 ≠ k2) (d03 : k0 ≠ k3) (d04 : k0 ≠ k4) (d05 : k0 ≠ k5) (d06 : k0 ≠ k6) (d12 : k1 ≠ k2) (d13 : k1 ≠ k3) (d14 : k1 ≠ k4) (d15 : k1 ≠ k5) (d16 : k1 ≠ k6) (d23 : k2 ≠ k3) (d24 : k2 ≠ k4) (d25 : k2 ≠ k5) (d26 : k2 ≠ k6) (d34 : k3 ≠ k4) (d35 : k3 ≠ k5) (d36 : k3 ≠ k6) (d45 : k4 ≠ k5) (d46 : k4 ≠ k6) (d56 : k5 ≠ k6)
    (h : Bad V k0 k4 k2 k5 k6 k0 k1 k2 k3) : False := by
  have z := R.play k4 h d04 (by simp)
  simp only [Equiv.swap_apply_left, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne d02.symm d24, Equiv.swap_apply_of_ne_of_ne d05.symm d45.symm, Equiv.swap_apply_of_ne_of_ne d06.symm d46.symm] at z
  rcases z with ⟨g,hf⟩ | g
  · exact win40256 R d01 d02 d03 d04 d05 d06 d12 d13 d14 d15 d16 d23 d24 d25 d26 d34 d35 d36 d45 d46 d56 g
  · exact win40256 R d01 d02 d03 d04 d05 d06 d12 d13 d14 d15 d16 d23 d24 d25 d26 d34 d35 d36 d45 d46 d56 g

private theorem win45046 (R : Rules V D) {k0 k1 k2 k3 k4 k5 k6 : Fin D}
    (d01 : k0 ≠ k1) (d02 : k0 ≠ k2) (d03 : k0 ≠ k3) (d04 : k0 ≠ k4) (d05 : k0 ≠ k5) (d06 : k0 ≠ k6) (d12 : k1 ≠ k2) (d13 : k1 ≠ k3) (d14 : k1 ≠ k4) (d15 : k1 ≠ k5) (d16 : k1 ≠ k6) (d23 : k2 ≠ k3) (d24 : k2 ≠ k4) (d25 : k2 ≠ k5) (d26 : k2 ≠ k6) (d34 : k3 ≠ k4) (d35 : k3 ≠ k5) (d36 : k3 ≠ k6) (d45 : k4 ≠ k5) (d46 : k4 ≠ k6) (d56 : k5 ≠ k6)
    (h : Bad V k4 k5 k0 k4 k6 k0 k1 k2 k3) : False := by
  have z := R.play k1 h d14.symm (by simp)
  simp only [Equiv.swap_apply_left, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne d45.symm d15.symm, Equiv.swap_apply_of_ne_of_ne d04 d01, Equiv.swap_apply_of_ne_of_ne d46.symm d16.symm] at z
  rcases z with ⟨g,hf⟩ | g
  · exact win04156 R d01.symm d12 d13 d15 d14 d16 d02 d03 d05 d04 d06 d23 d25 d24 d26 d35 d34 d36 d45.symm d56 d46 g.flipT
  · exact g.legal.2.2.2.2.2.2.1 rfl

private theorem win45064 (R : Rules V D) {k0 k1 k2 k3 k4 k5 k6 : Fin D}
    (d01 : k0 ≠ k1) (d02 : k0 ≠ k2) (d03 : k0 ≠ k3) (d04 : k0 ≠ k4) (d05 : k0 ≠ k5) (d06 : k0 ≠ k6) (d12 : k1 ≠ k2) (d13 : k1 ≠ k3) (d14 : k1 ≠ k4) (d15 : k1 ≠ k5) (d16 : k1 ≠ k6) (d23 : k2 ≠ k3) (d24 : k2 ≠ k4) (d25 : k2 ≠ k5) (d26 : k2 ≠ k6) (d34 : k3 ≠ k4) (d35 : k3 ≠ k5) (d36 : k3 ≠ k6) (d45 : k4 ≠ k5) (d46 : k4 ≠ k6) (d56 : k5 ≠ k6)
    (h : Bad V k4 k5 k0 k6 k4 k0 k1 k2 k3) : False := by
  have z := R.play k2 h d24.symm (by simp)
  simp only [Equiv.swap_apply_left, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne d45.symm d25.symm, Equiv.swap_apply_of_ne_of_ne d04 d02, Equiv.swap_apply_of_ne_of_ne d46.symm d26.symm] at z
  rcases z with ⟨g,hf⟩ | g
  · exact win04256 R d23 d02.symm d12.symm d25 d24 d26 d03.symm d13.symm d35 d34 d36 d01 d05 d04 d06 d15 d14 d16 d45.symm d56 d46 g.rev
  · exact g.legal.2.2.2.2.2.2.2.1 rfl

private theorem win45067 (R : Rules V D) {k0 k1 k2 k3 k4 k5 k6 k7 : Fin D}
    (d01 : k0 ≠ k1) (d02 : k0 ≠ k2) (d03 : k0 ≠ k3) (d04 : k0 ≠ k4) (d05 : k0 ≠ k5) (d06 : k0 ≠ k6) (d07 : k0 ≠ k7) (d12 : k1 ≠ k2) (d13 : k1 ≠ k3) (d14 : k1 ≠ k4) (d15 : k1 ≠ k5) (d16 : k1 ≠ k6) (d17 : k1 ≠ k7) (d23 : k2 ≠ k3) (d24 : k2 ≠ k4) (d25 : k2 ≠ k5) (d26 : k2 ≠ k6) (d27 : k2 ≠ k7) (d34 : k3 ≠ k4) (d35 : k3 ≠ k5) (d36 : k3 ≠ k6) (d37 : k3 ≠ k7) (d45 : k4 ≠ k5) (d46 : k4 ≠ k6) (d47 : k4 ≠ k7) (d56 : k5 ≠ k6) (d57 : k5 ≠ k7) (d67 : k6 ≠ k7)
    (h : Bad V k4 k5 k0 k6 k7 k0 k1 k2 k3) : False := by
  have z := R.play k1 h d14.symm (by simp)
  simp only [Equiv.swap_apply_left, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne d45.symm d15.symm, Equiv.swap_apply_of_ne_of_ne d04 d01, Equiv.swap_apply_of_ne_of_ne d46.symm d16.symm, Equiv.swap_apply_of_ne_of_ne d47.symm d17.symm] at z
  rcases z with ⟨g,hf⟩ | g
  · exact win04156 R d01.symm d12 d13 d15 d16 d17 d02 d03 d05 d06 d07 d23 d25 d26 d27 d35 d36 d37 d56 d57 d67 g.flipT
  · exact win04156 R d01.symm d12 d13 d15 d16 d17 d02 d03 d05 d06 d07 d23 d25 d26 d27 d35 d36 d37 d56 d57 d67 g.flipT

private theorem win04056 (R : Rules V D) {k0 k1 k2 k3 k4 k5 k6 : Fin D}
    (d01 : k0 ≠ k1) (d02 : k0 ≠ k2) (d03 : k0 ≠ k3) (d04 : k0 ≠ k4) (d05 : k0 ≠ k5) (d06 : k0 ≠ k6) (d12 : k1 ≠ k2) (d13 : k1 ≠ k3) (d14 : k1 ≠ k4) (d15 : k1 ≠ k5) (d16 : k1 ≠ k6) (d23 : k2 ≠ k3) (d24 : k2 ≠ k4) (d25 : k2 ≠ k5) (d26 : k2 ≠ k6) (d34 : k3 ≠ k4) (d35 : k3 ≠ k5) (d36 : k3 ≠ k6) (d45 : k4 ≠ k5) (d46 : k4 ≠ k6) (d56 : k5 ≠ k6)
    (h : Bad V k0 k4 k0 k5 k6 k0 k1 k2 k3) : False := by
  have z := R.play k5 h d05 (by simp)
  simp only [Equiv.swap_apply_left, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne d04.symm d45, Equiv.swap_apply_of_ne_of_ne d06.symm d56.symm] at z
  rcases z with ⟨g,hf⟩ | g
  · exact win45046 R d01 d02 d03 d05 d04 d06 d12 d13 d15 d14 d16 d23 d25 d24 d26 d35 d34 d36 d45.symm d56 d46 g
  · exact g.legal.2.2.2.2.2.1 rfl

private theorem win40456 (R : Rules V D) {k0 k1 k2 k3 k4 k5 k6 : Fin D}
    (d01 : k0 ≠ k1) (d02 : k0 ≠ k2) (d03 : k0 ≠ k3) (d04 : k0 ≠ k4) (d05 : k0 ≠ k5) (d06 : k0 ≠ k6) (d12 : k1 ≠ k2) (d13 : k1 ≠ k3) (d14 : k1 ≠ k4) (d15 : k1 ≠ k5) (d16 : k1 ≠ k6) (d23 : k2 ≠ k3) (d24 : k2 ≠ k4) (d25 : k2 ≠ k5) (d26 : k2 ≠ k6) (d34 : k3 ≠ k4) (d35 : k3 ≠ k5) (d36 : k3 ≠ k6) (d45 : k4 ≠ k5) (d46 : k4 ≠ k6) (d56 : k5 ≠ k6)
    (h : Bad V k4 k0 k4 k5 k6 k0 k1 k2 k3) : False := by
  have z := R.play k0 h d04.symm (by simp)
  simp only [Equiv.swap_apply_left, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne d45.symm d05.symm, Equiv.swap_apply_of_ne_of_ne d46.symm d06.symm] at z
  rcases z with ⟨g,hf⟩ | g
  · exact hf ⟨trivial,trivial⟩
  · exact win04056 R d01 d02 d03 d04 d05 d06 d12 d13 d14 d15 d16 d23 d24 d25 d26 d34 d35 d36 d45 d46 d56 g

private theorem win01456 (R : Rules V D) {k0 k1 k2 k3 k4 k5 k6 : Fin D}
    (d01 : k0 ≠ k1) (d02 : k0 ≠ k2) (d03 : k0 ≠ k3) (d04 : k0 ≠ k4) (d05 : k0 ≠ k5) (d06 : k0 ≠ k6) (d12 : k1 ≠ k2) (d13 : k1 ≠ k3) (d14 : k1 ≠ k4) (d15 : k1 ≠ k5) (d16 : k1 ≠ k6) (d23 : k2 ≠ k3) (d24 : k2 ≠ k4) (d25 : k2 ≠ k5) (d26 : k2 ≠ k6) (d34 : k3 ≠ k4) (d35 : k3 ≠ k5) (d36 : k3 ≠ k6) (d45 : k4 ≠ k5) (d46 : k4 ≠ k6) (d56 : k5 ≠ k6)
    (h : Bad V k0 k1 k4 k5 k6 k0 k1 k2 k3) : False := by
  have z := R.play k4 h d04 (by simp)
  simp only [Equiv.swap_apply_left, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne d01.symm d14, Equiv.swap_apply_of_ne_of_ne d05.symm d45.symm, Equiv.swap_apply_of_ne_of_ne d06.symm d46.symm] at z
  rcases z with ⟨g,hf⟩ | g
  · exact win40456 R d01.symm d12 d13 d14 d15 d16 d02 d03 d04 d05 d06 d23 d24 d25 d26 d34 d35 d36 d45 d46 d56 g.flipT
  · exact win40156 R d01.symm d12 d13 d14 d15 d16 d02 d03 d04 d05 d06 d23 d24 d25 d26 d34 d35 d36 d45 d46 d56 g.flipT

private theorem win02456 (R : Rules V D) {k0 k1 k2 k3 k4 k5 k6 : Fin D}
    (d01 : k0 ≠ k1) (d02 : k0 ≠ k2) (d03 : k0 ≠ k3) (d04 : k0 ≠ k4) (d05 : k0 ≠ k5) (d06 : k0 ≠ k6) (d12 : k1 ≠ k2) (d13 : k1 ≠ k3) (d14 : k1 ≠ k4) (d15 : k1 ≠ k5) (d16 : k1 ≠ k6) (d23 : k2 ≠ k3) (d24 : k2 ≠ k4) (d25 : k2 ≠ k5) (d26 : k2 ≠ k6) (d34 : k3 ≠ k4) (d35 : k3 ≠ k5) (d36 : k3 ≠ k6) (d45 : k4 ≠ k5) (d46 : k4 ≠ k6) (d56 : k5 ≠ k6)
    (h : Bad V k0 k2 k4 k5 k6 k0 k1 k2 k3) : False := by
  have z := R.play k4 h d04 (by simp)
  simp only [Equiv.swap_apply_left, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne d02.symm d24, Equiv.swap_apply_of_ne_of_ne d05.symm d45.symm, Equiv.swap_apply_of_ne_of_ne d06.symm d46.symm] at z
  rcases z with ⟨g,hf⟩ | g
  · exact win40456 R d23 d02.symm d12.symm d24 d26 d25 d03.symm d13.symm d34 d36 d35 d01 d04 d06 d05 d14 d16 d15 d46 d45 d56.symm g.rev
  · exact win40256 R d23 d02.symm d12.symm d24 d26 d25 d03.symm d13.symm d34 d36 d35 d01 d04 d06 d05 d14 d16 d15 d46 d45 d56.symm g.rev

private theorem win40546 (R : Rules V D) {k0 k1 k2 k3 k4 k5 k6 : Fin D}
    (d01 : k0 ≠ k1) (d02 : k0 ≠ k2) (d03 : k0 ≠ k3) (d04 : k0 ≠ k4) (d05 : k0 ≠ k5) (d06 : k0 ≠ k6) (d12 : k1 ≠ k2) (d13 : k1 ≠ k3) (d14 : k1 ≠ k4) (d15 : k1 ≠ k5) (d16 : k1 ≠ k6) (d23 : k2 ≠ k3) (d24 : k2 ≠ k4) (d25 : k2 ≠ k5) (d26 : k2 ≠ k6) (d34 : k3 ≠ k4) (d35 : k3 ≠ k5) (d36 : k3 ≠ k6) (d45 : k4 ≠ k5) (d46 : k4 ≠ k6) (d56 : k5 ≠ k6)
    (h : Bad V k4 k0 k5 k4 k6 k0 k1 k2 k3) : False := by
  have z := R.play k1 h d14.symm (by simp)
  simp only [Equiv.swap_apply_left, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne d04 d01, Equiv.swap_apply_of_ne_of_ne d45.symm d15.symm, Equiv.swap_apply_of_ne_of_ne d46.symm d16.symm] at z
  rcases z with ⟨g,hf⟩ | g
  · exact win01456 R d01.symm d12 d13 d15 d14 d16 d02 d03 d05 d04 d06 d23 d25 d24 d26 d35 d34 d36 d45.symm d56 d46 g.flipT
  · exact g.legal.2.2.2.2.2.2.1 rfl

private theorem win40564 (R : Rules V D) {k0 k1 k2 k3 k4 k5 k6 : Fin D}
    (d01 : k0 ≠ k1) (d02 : k0 ≠ k2) (d03 : k0 ≠ k3) (d04 : k0 ≠ k4) (d05 : k0 ≠ k5) (d06 : k0 ≠ k6) (d12 : k1 ≠ k2) (d13 : k1 ≠ k3) (d14 : k1 ≠ k4) (d15 : k1 ≠ k5) (d16 : k1 ≠ k6) (d23 : k2 ≠ k3) (d24 : k2 ≠ k4) (d25 : k2 ≠ k5) (d26 : k2 ≠ k6) (d34 : k3 ≠ k4) (d35 : k3 ≠ k5) (d36 : k3 ≠ k6) (d45 : k4 ≠ k5) (d46 : k4 ≠ k6) (d56 : k5 ≠ k6)
    (h : Bad V k4 k0 k5 k6 k4 k0 k1 k2 k3) : False := by
  have z := R.play k2 h d24.symm (by simp)
  simp only [Equiv.swap_apply_left, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne d04 d02, Equiv.swap_apply_of_ne_of_ne d45.symm d25.symm, Equiv.swap_apply_of_ne_of_ne d46.symm d26.symm] at z
  rcases z with ⟨g,hf⟩ | g
  · exact win02456 R d23 d02.symm d12.symm d25 d24 d26 d03.symm d13.symm d35 d34 d36 d01 d05 d04 d06 d15 d14 d16 d45.symm d56 d46 g.rev
  · exact g.legal.2.2.2.2.2.2.2.1 rfl

private theorem win40567 (R : Rules V D) {k0 k1 k2 k3 k4 k5 k6 k7 : Fin D}
    (d01 : k0 ≠ k1) (d02 : k0 ≠ k2) (d03 : k0 ≠ k3) (d04 : k0 ≠ k4) (d05 : k0 ≠ k5) (d06 : k0 ≠ k6) (d07 : k0 ≠ k7) (d12 : k1 ≠ k2) (d13 : k1 ≠ k3) (d14 : k1 ≠ k4) (d15 : k1 ≠ k5) (d16 : k1 ≠ k6) (d17 : k1 ≠ k7) (d23 : k2 ≠ k3) (d24 : k2 ≠ k4) (d25 : k2 ≠ k5) (d26 : k2 ≠ k6) (d27 : k2 ≠ k7) (d34 : k3 ≠ k4) (d35 : k3 ≠ k5) (d36 : k3 ≠ k6) (d37 : k3 ≠ k7) (d45 : k4 ≠ k5) (d46 : k4 ≠ k6) (d47 : k4 ≠ k7) (d56 : k5 ≠ k6) (d57 : k5 ≠ k7) (d67 : k6 ≠ k7)
    (h : Bad V k4 k0 k5 k6 k7 k0 k1 k2 k3) : False := by
  have z := R.play k1 h d14.symm (by simp)
  simp only [Equiv.swap_apply_left, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne d04 d01, Equiv.swap_apply_of_ne_of_ne d45.symm d15.symm, Equiv.swap_apply_of_ne_of_ne d46.symm d16.symm, Equiv.swap_apply_of_ne_of_ne d47.symm d17.symm] at z
  rcases z with ⟨g,hf⟩ | g
  · exact win01456 R d01.symm d12 d13 d15 d16 d17 d02 d03 d05 d06 d07 d23 d25 d26 d27 d35 d36 d37 d56 d57 d67 g.flipT
  · exact win01456 R d01.symm d12 d13 d15 d16 d17 d02 d03 d05 d06 d07 d23 d25 d26 d27 d35 d36 d37 d56 d57 d67 g.flipT

private theorem win04546 (R : Rules V D) {k0 k1 k2 k3 k4 k5 k6 : Fin D}
    (d01 : k0 ≠ k1) (d02 : k0 ≠ k2) (d03 : k0 ≠ k3) (d04 : k0 ≠ k4) (d05 : k0 ≠ k5) (d06 : k0 ≠ k6) (d12 : k1 ≠ k2) (d13 : k1 ≠ k3) (d14 : k1 ≠ k4) (d15 : k1 ≠ k5) (d16 : k1 ≠ k6) (d23 : k2 ≠ k3) (d24 : k2 ≠ k4) (d25 : k2 ≠ k5) (d26 : k2 ≠ k6) (d34 : k3 ≠ k4) (d35 : k3 ≠ k5) (d36 : k3 ≠ k6) (d45 : k4 ≠ k5) (d46 : k4 ≠ k6) (d56 : k5 ≠ k6)
    (h : Bad V k0 k4 k5 k4 k6 k0 k1 k2 k3) : False := by
  have z := R.play k4 h d04 (by simp)
  simp only [Equiv.swap_apply_left, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne d05.symm d45.symm, Equiv.swap_apply_of_ne_of_ne d06.symm d46.symm] at z
  rcases z with ⟨g,hf⟩ | g
  · exact win40546 R d01 d02 d03 d04 d05 d06 d12 d13 d14 d15 d16 d23 d24 d25 d26 d34 d35 d36 d45 d46 d56 g
  · exact g.legal.2.2.2.2.2.1 rfl

private theorem win04564 (R : Rules V D) {k0 k1 k2 k3 k4 k5 k6 : Fin D}
    (d01 : k0 ≠ k1) (d02 : k0 ≠ k2) (d03 : k0 ≠ k3) (d04 : k0 ≠ k4) (d05 : k0 ≠ k5) (d06 : k0 ≠ k6) (d12 : k1 ≠ k2) (d13 : k1 ≠ k3) (d14 : k1 ≠ k4) (d15 : k1 ≠ k5) (d16 : k1 ≠ k6) (d23 : k2 ≠ k3) (d24 : k2 ≠ k4) (d25 : k2 ≠ k5) (d26 : k2 ≠ k6) (d34 : k3 ≠ k4) (d35 : k3 ≠ k5) (d36 : k3 ≠ k6) (d45 : k4 ≠ k5) (d46 : k4 ≠ k6) (d56 : k5 ≠ k6)
    (h : Bad V k0 k4 k5 k6 k4 k0 k1 k2 k3) : False := by
  have z := R.play k4 h d04 (by simp)
  simp only [Equiv.swap_apply_left, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne d05.symm d45.symm, Equiv.swap_apply_of_ne_of_ne d06.symm d46.symm] at z
  rcases z with ⟨g,hf⟩ | g
  · exact win40564 R d01 d02 d03 d04 d05 d06 d12 d13 d14 d15 d16 d23 d24 d25 d26 d34 d35 d36 d45 d46 d56 g
  · exact win40560 R d01 d02 d03 d04 d05 d06 d12 d13 d14 d15 d16 d23 d24 d25 d26 d34 d35 d36 d45 d46 d56 g

private theorem win04567 (R : Rules V D) {k0 k1 k2 k3 k4 k5 k6 k7 : Fin D}
    (d01 : k0 ≠ k1) (d02 : k0 ≠ k2) (d03 : k0 ≠ k3) (d04 : k0 ≠ k4) (d05 : k0 ≠ k5) (d06 : k0 ≠ k6) (d07 : k0 ≠ k7) (d12 : k1 ≠ k2) (d13 : k1 ≠ k3) (d14 : k1 ≠ k4) (d15 : k1 ≠ k5) (d16 : k1 ≠ k6) (d17 : k1 ≠ k7) (d23 : k2 ≠ k3) (d24 : k2 ≠ k4) (d25 : k2 ≠ k5) (d26 : k2 ≠ k6) (d27 : k2 ≠ k7) (d34 : k3 ≠ k4) (d35 : k3 ≠ k5) (d36 : k3 ≠ k6) (d37 : k3 ≠ k7) (d45 : k4 ≠ k5) (d46 : k4 ≠ k6) (d47 : k4 ≠ k7) (d56 : k5 ≠ k6) (d57 : k5 ≠ k7) (d67 : k6 ≠ k7)
    (h : Bad V k0 k4 k5 k6 k7 k0 k1 k2 k3) : False := by
  have z := R.play k4 h d04 (by simp)
  simp only [Equiv.swap_apply_left, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne d05.symm d45.symm, Equiv.swap_apply_of_ne_of_ne d06.symm d46.symm, Equiv.swap_apply_of_ne_of_ne d07.symm d47.symm] at z
  rcases z with ⟨g,hf⟩ | g
  · exact win40567 R d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 g
  · exact win40567 R d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 g

private theorem win45456 (R : Rules V D) {k0 k1 k2 k3 k4 k5 k6 : Fin D}
    (d01 : k0 ≠ k1) (d02 : k0 ≠ k2) (d03 : k0 ≠ k3) (d04 : k0 ≠ k4) (d05 : k0 ≠ k5) (d06 : k0 ≠ k6) (d12 : k1 ≠ k2) (d13 : k1 ≠ k3) (d14 : k1 ≠ k4) (d15 : k1 ≠ k5) (d16 : k1 ≠ k6) (d23 : k2 ≠ k3) (d24 : k2 ≠ k4) (d25 : k2 ≠ k5) (d26 : k2 ≠ k6) (d34 : k3 ≠ k4) (d35 : k3 ≠ k5) (d36 : k3 ≠ k6) (d45 : k4 ≠ k5) (d46 : k4 ≠ k6) (d56 : k5 ≠ k6)
    (h : Bad V k4 k5 k4 k5 k6 k0 k1 k2 k3) : False := by
  have z := R.play k0 h d04.symm (by simp)
  simp only [Equiv.swap_apply_left, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne d45.symm d05.symm, Equiv.swap_apply_of_ne_of_ne d46.symm d06.symm] at z
  rcases z with ⟨g,hf⟩ | g
  · exact win04546 R d01 d02 d03 d05 d04 d06 d12 d13 d15 d14 d16 d23 d25 d24 d26 d35 d34 d36 d45.symm d56 d46 g
  · exact win04045 R d01 d02 d03 d05 d06 d12 d13 d15 d16 d23 d25 d26 d35 d36 d56 g

private theorem win45467 (R : Rules V D) {k0 k1 k2 k3 k4 k5 k6 k7 : Fin D}
    (d01 : k0 ≠ k1) (d02 : k0 ≠ k2) (d03 : k0 ≠ k3) (d04 : k0 ≠ k4) (d05 : k0 ≠ k5) (d06 : k0 ≠ k6) (d07 : k0 ≠ k7) (d12 : k1 ≠ k2) (d13 : k1 ≠ k3) (d14 : k1 ≠ k4) (d15 : k1 ≠ k5) (d16 : k1 ≠ k6) (d17 : k1 ≠ k7) (d23 : k2 ≠ k3) (d24 : k2 ≠ k4) (d25 : k2 ≠ k5) (d26 : k2 ≠ k6) (d27 : k2 ≠ k7) (d34 : k3 ≠ k4) (d35 : k3 ≠ k5) (d36 : k3 ≠ k6) (d37 : k3 ≠ k7) (d45 : k4 ≠ k5) (d46 : k4 ≠ k6) (d47 : k4 ≠ k7) (d56 : k5 ≠ k6) (d57 : k5 ≠ k7) (d67 : k6 ≠ k7)
    (h : Bad V k4 k5 k4 k6 k7 k0 k1 k2 k3) : False := by
  have z := R.play k0 h d04.symm (by simp)
  simp only [Equiv.swap_apply_left, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne d45.symm d05.symm, Equiv.swap_apply_of_ne_of_ne d46.symm d06.symm, Equiv.swap_apply_of_ne_of_ne d47.symm d07.symm] at z
  rcases z with ⟨g,hf⟩ | g
  · exact win04567 R d01 d02 d03 d05 d04 d06 d07 d12 d13 d15 d14 d16 d17 d23 d25 d24 d26 d27 d35 d34 d36 d37 d45.symm d56 d57 d46 d47 d67 g
  · exact win04056 R d01 d02 d03 d05 d06 d07 d12 d13 d15 d16 d17 d23 d25 d26 d27 d35 d36 d37 d56 d57 d67 g

private theorem win45645 (R : Rules V D) {k0 k1 k2 k3 k4 k5 k6 : Fin D}
    (d01 : k0 ≠ k1) (d02 : k0 ≠ k2) (d03 : k0 ≠ k3) (d04 : k0 ≠ k4) (d05 : k0 ≠ k5) (d06 : k0 ≠ k6) (d12 : k1 ≠ k2) (d13 : k1 ≠ k3) (d14 : k1 ≠ k4) (d15 : k1 ≠ k5) (d16 : k1 ≠ k6) (d23 : k2 ≠ k3) (d24 : k2 ≠ k4) (d25 : k2 ≠ k5) (d26 : k2 ≠ k6) (d34 : k3 ≠ k4) (d35 : k3 ≠ k5) (d36 : k3 ≠ k6) (d45 : k4 ≠ k5) (d46 : k4 ≠ k6) (d56 : k5 ≠ k6)
    (h : Bad V k4 k5 k6 k4 k5 k0 k1 k2 k3) : False := by
  have z := R.play k0 h d04.symm (by simp)
  simp only [Equiv.swap_apply_left, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne d45.symm d05.symm, Equiv.swap_apply_of_ne_of_ne d46.symm d06.symm] at z
  rcases z with ⟨g,hf⟩ | g
  · exact win04564 R d01 d02 d03 d05 d06 d04 d12 d13 d15 d16 d14 d23 d25 d26 d24 d35 d36 d34 d56 d45.symm d46.symm g
  · exact g.legal.2.2.2.2.2.1 rfl

private theorem win45647 (R : Rules V D) {k0 k1 k2 k3 k4 k5 k6 k7 : Fin D}
    (d01 : k0 ≠ k1) (d02 : k0 ≠ k2) (d03 : k0 ≠ k3) (d04 : k0 ≠ k4) (d05 : k0 ≠ k5) (d06 : k0 ≠ k6) (d07 : k0 ≠ k7) (d12 : k1 ≠ k2) (d13 : k1 ≠ k3) (d14 : k1 ≠ k4) (d15 : k1 ≠ k5) (d16 : k1 ≠ k6) (d17 : k1 ≠ k7) (d23 : k2 ≠ k3) (d24 : k2 ≠ k4) (d25 : k2 ≠ k5) (d26 : k2 ≠ k6) (d27 : k2 ≠ k7) (d34 : k3 ≠ k4) (d35 : k3 ≠ k5) (d36 : k3 ≠ k6) (d37 : k3 ≠ k7) (d45 : k4 ≠ k5) (d46 : k4 ≠ k6) (d47 : k4 ≠ k7) (d56 : k5 ≠ k6) (d57 : k5 ≠ k7) (d67 : k6 ≠ k7)
    (h : Bad V k4 k5 k6 k4 k7 k0 k1 k2 k3) : False := by
  have z := R.play k0 h d04.symm (by simp)
  simp only [Equiv.swap_apply_left, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne d45.symm d05.symm, Equiv.swap_apply_of_ne_of_ne d46.symm d06.symm, Equiv.swap_apply_of_ne_of_ne d47.symm d07.symm] at z
  rcases z with ⟨g,hf⟩ | g
  · exact win04567 R d01 d02 d03 d05 d06 d04 d07 d12 d13 d15 d16 d14 d17 d23 d25 d26 d24 d27 d35 d36 d34 d37 d56 d45.symm d57 d46.symm d67 d47 g
  · exact g.legal.2.2.2.2.2.1 rfl

private theorem win45657 (R : Rules V D) {k0 k1 k2 k3 k4 k5 k6 k7 : Fin D}
    (d01 : k0 ≠ k1) (d02 : k0 ≠ k2) (d03 : k0 ≠ k3) (d04 : k0 ≠ k4) (d05 : k0 ≠ k5) (d06 : k0 ≠ k6) (d07 : k0 ≠ k7) (d12 : k1 ≠ k2) (d13 : k1 ≠ k3) (d14 : k1 ≠ k4) (d15 : k1 ≠ k5) (d16 : k1 ≠ k6) (d17 : k1 ≠ k7) (d23 : k2 ≠ k3) (d24 : k2 ≠ k4) (d25 : k2 ≠ k5) (d26 : k2 ≠ k6) (d27 : k2 ≠ k7) (d34 : k3 ≠ k4) (d35 : k3 ≠ k5) (d36 : k3 ≠ k6) (d37 : k3 ≠ k7) (d45 : k4 ≠ k5) (d46 : k4 ≠ k6) (d47 : k4 ≠ k7) (d56 : k5 ≠ k6) (d57 : k5 ≠ k7) (d67 : k6 ≠ k7)
    (h : Bad V k4 k5 k6 k5 k7 k0 k1 k2 k3) : False := by
  have z := R.play k0 h d04.symm (by simp)
  simp only [Equiv.swap_apply_left, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne d45.symm d05.symm, Equiv.swap_apply_of_ne_of_ne d46.symm d06.symm, Equiv.swap_apply_of_ne_of_ne d47.symm d07.symm] at z
  rcases z with ⟨g,hf⟩ | g
  · exact win04546 R d01 d02 d03 d05 d06 d07 d12 d13 d15 d16 d17 d23 d25 d26 d27 d35 d36 d37 d56 d57 d67 g
  · exact win04546 R d01 d02 d03 d05 d06 d07 d12 d13 d15 d16 d17 d23 d25 d26 d27 d35 d36 d37 d56 d57 d67 g

private theorem win45678 (R : Rules V D) {k0 k1 k2 k3 k4 k5 k6 k7 k8 : Fin D}
    (d01 : k0 ≠ k1) (d02 : k0 ≠ k2) (d03 : k0 ≠ k3) (d04 : k0 ≠ k4) (d05 : k0 ≠ k5) (d06 : k0 ≠ k6) (d07 : k0 ≠ k7) (d08 : k0 ≠ k8) (d12 : k1 ≠ k2) (d13 : k1 ≠ k3) (d14 : k1 ≠ k4) (d15 : k1 ≠ k5) (d16 : k1 ≠ k6) (d17 : k1 ≠ k7) (d18 : k1 ≠ k8) (d23 : k2 ≠ k3) (d24 : k2 ≠ k4) (d25 : k2 ≠ k5) (d26 : k2 ≠ k6) (d27 : k2 ≠ k7) (d28 : k2 ≠ k8) (d34 : k3 ≠ k4) (d35 : k3 ≠ k5) (d36 : k3 ≠ k6) (d37 : k3 ≠ k7) (d38 : k3 ≠ k8) (d45 : k4 ≠ k5) (d46 : k4 ≠ k6) (d47 : k4 ≠ k7) (d48 : k4 ≠ k8) (d56 : k5 ≠ k6) (d57 : k5 ≠ k7) (d58 : k5 ≠ k8) (d67 : k6 ≠ k7) (d68 : k6 ≠ k8) (d78 : k7 ≠ k8)
    (h : Bad V k4 k5 k6 k7 k8 k0 k1 k2 k3) : False := by
  have z := R.play k0 h d04.symm (by simp)
  simp only [Equiv.swap_apply_left, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne d45.symm d05.symm, Equiv.swap_apply_of_ne_of_ne d46.symm d06.symm, Equiv.swap_apply_of_ne_of_ne d47.symm d07.symm, Equiv.swap_apply_of_ne_of_ne d48.symm d08.symm] at z
  rcases z with ⟨g,hf⟩ | g
  · exact win04567 R d01 d02 d03 d05 d06 d07 d08 d12 d13 d15 d16 d17 d18 d23 d25 d26 d27 d28 d35 d36 d37 d38 d56 d57 d58 d67 d68 d78 g
  · exact win04567 R d01 d02 d03 d05 d06 d07 d08 d12 d13 d15 d16 d17 d18 d23 d25 d26 d27 d28 d35 d36 d37 d38 d56 d57 d58 d67 d68 d78 g

private theorem split4567 (R : Rules V D) {k0 k1 k2 k3 k4 k5 k6 k7 r4 : Fin D}
    (d01 : k0 ≠ k1) (d02 : k0 ≠ k2) (d03 : k0 ≠ k3) (d04 : k0 ≠ k4) (d05 : k0 ≠ k5) (d06 : k0 ≠ k6) (d07 : k0 ≠ k7) (d12 : k1 ≠ k2) (d13 : k1 ≠ k3) (d14 : k1 ≠ k4) (d15 : k1 ≠ k5) (d16 : k1 ≠ k6) (d17 : k1 ≠ k7) (d23 : k2 ≠ k3) (d24 : k2 ≠ k4) (d25 : k2 ≠ k5) (d26 : k2 ≠ k6) (d27 : k2 ≠ k7) (d34 : k3 ≠ k4) (d35 : k3 ≠ k5) (d36 : k3 ≠ k6) (d37 : k3 ≠ k7) (d45 : k4 ≠ k5) (d46 : k4 ≠ k6) (d47 : k4 ≠ k7) (d56 : k5 ≠ k6) (d57 : k5 ≠ k7) (d67 : k6 ≠ k7)
    (h : Bad V k4 k5 k6 k7 r4 k0 k1 k2 k3) : False := by
  by_cases h0 : r4 = k0
  · subst r4
    exact win45627 R d23 d02.symm d12.symm d24 d25 d26 d27 d03.symm d13.symm d34 d35 d36 d37 d01 d04 d05 d06 d07 d14 d15 d16 d17 d45 d46 d47 d56 d57 d67 h.rev
  by_cases h1 : r4 = k1
  · subst r4
    exact win45627 R d23 d12.symm d02.symm d24 d25 d26 d27 d13.symm d03.symm d34 d35 d36 d37 d01.symm d14 d15 d16 d17 d04 d05 d06 d07 d45 d46 d47 d56 d57 d67 h.rev.flipU
  by_cases h2 : r4 = k2
  · subst r4
    exact h.legal.2.2.2.2.2.2.2.1 rfl
  by_cases h3 : r4 = k3
  · subst r4
    exact h.legal.2.2.2.2.2.2.2.2 rfl
  by_cases h4 : r4 = k4
  · subst r4
    exact win45647 R d23 d02.symm d12.symm d24 d25 d26 d27 d03.symm d13.symm d34 d35 d36 d37 d01 d04 d05 d06 d07 d14 d15 d16 d17 d45 d46 d47 d56 d57 d67 h.rev
  by_cases h5 : r4 = k5
  · subst r4
    exact win45657 R d23 d02.symm d12.symm d24 d25 d26 d27 d03.symm d13.symm d34 d35 d36 d37 d01 d04 d05 d06 d07 d14 d15 d16 d17 d45 d46 d47 d56 d57 d67 h.rev
  by_cases h6 : r4 = k6
  · subst r4
    exact h.legal.2.2.2.1 rfl
  by_cases h7 : r4 = k7
  · subst r4
    exact h.legal.2.2.2.2.1 rfl
  let k8 := r4
  have d08 : k0 ≠ k8 := Ne.symm h0
  have d18 : k1 ≠ k8 := Ne.symm h1
  have d28 : k2 ≠ k8 := Ne.symm h2
  have d38 : k3 ≠ k8 := Ne.symm h3
  have d48 : k4 ≠ k8 := Ne.symm h4
  have d58 : k5 ≠ k8 := Ne.symm h5
  have d68 : k6 ≠ k8 := Ne.symm h6
  have d78 : k7 ≠ k8 := Ne.symm h7
  exact win45678 R d01 d02 d03 d04 d05 d06 d07 d08 d12 d13 d14 d15 d16 d17 d18 d23 d24 d25 d26 d27 d28 d34 d35 d36 d37 d38 d45 d46 d47 d48 d56 d57 d58 d67 d68 d78 h

private theorem split4565 (R : Rules V D) {k0 k1 k2 k3 k4 k5 k6 r4 : Fin D}
    (d01 : k0 ≠ k1) (d02 : k0 ≠ k2) (d03 : k0 ≠ k3) (d04 : k0 ≠ k4) (d05 : k0 ≠ k5) (d06 : k0 ≠ k6) (d12 : k1 ≠ k2) (d13 : k1 ≠ k3) (d14 : k1 ≠ k4) (d15 : k1 ≠ k5) (d16 : k1 ≠ k6) (d23 : k2 ≠ k3) (d24 : k2 ≠ k4) (d25 : k2 ≠ k5) (d26 : k2 ≠ k6) (d34 : k3 ≠ k4) (d35 : k3 ≠ k5) (d36 : k3 ≠ k6) (d45 : k4 ≠ k5) (d46 : k4 ≠ k6) (d56 : k5 ≠ k6)
    (h : Bad V k4 k5 k6 k5 r4 k0 k1 k2 k3) : False := by
  by_cases h0 : r4 = k0
  · subst r4
    exact win45625 R d23 d02.symm d12.symm d24 d25 d26 d03.symm d13.symm d34 d35 d36 d01 d04 d05 d06 d14 d15 d16 d45 d46 d56 h.rev
  by_cases h1 : r4 = k1
  · subst r4
    exact win45625 R d23 d12.symm d02.symm d24 d25 d26 d13.symm d03.symm d34 d35 d36 d01.symm d14 d15 d16 d04 d05 d06 d45 d46 d56 h.rev.flipU
  by_cases h2 : r4 = k2
  · subst r4
    exact h.legal.2.2.2.2.2.2.2.1 rfl
  by_cases h3 : r4 = k3
  · subst r4
    exact h.legal.2.2.2.2.2.2.2.2 rfl
  by_cases h4 : r4 = k4
  · subst r4
    exact win45645 R d23 d02.symm d12.symm d24 d25 d26 d03.symm d13.symm d34 d35 d36 d01 d04 d05 d06 d14 d15 d16 d45 d46 d56 h.rev
  by_cases h5 : r4 = k5
  · subst r4
    exact h.legal.2.2.2.2.1 rfl
  by_cases h6 : r4 = k6
  · subst r4
    exact h.legal.2.2.2.1 rfl
  let k7 := r4
  have d07 : k0 ≠ k7 := Ne.symm h0
  have d17 : k1 ≠ k7 := Ne.symm h1
  have d27 : k2 ≠ k7 := Ne.symm h2
  have d37 : k3 ≠ k7 := Ne.symm h3
  have d47 : k4 ≠ k7 := Ne.symm h4
  have d57 : k5 ≠ k7 := Ne.symm h5
  have d67 : k6 ≠ k7 := Ne.symm h6
  exact win45657 R d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 h

private theorem split4564 (R : Rules V D) {k0 k1 k2 k3 k4 k5 k6 r4 : Fin D}
    (d01 : k0 ≠ k1) (d02 : k0 ≠ k2) (d03 : k0 ≠ k3) (d04 : k0 ≠ k4) (d05 : k0 ≠ k5) (d06 : k0 ≠ k6) (d12 : k1 ≠ k2) (d13 : k1 ≠ k3) (d14 : k1 ≠ k4) (d15 : k1 ≠ k5) (d16 : k1 ≠ k6) (d23 : k2 ≠ k3) (d24 : k2 ≠ k4) (d25 : k2 ≠ k5) (d26 : k2 ≠ k6) (d34 : k3 ≠ k4) (d35 : k3 ≠ k5) (d36 : k3 ≠ k6) (d45 : k4 ≠ k5) (d46 : k4 ≠ k6) (d56 : k5 ≠ k6)
    (h : Bad V k4 k5 k6 k4 r4 k0 k1 k2 k3) : False := by
  by_cases h0 : r4 = k0
  · subst r4
    exact win45624 R d23 d02.symm d12.symm d24 d25 d26 d03.symm d13.symm d34 d35 d36 d01 d04 d05 d06 d14 d15 d16 d45 d46 d56 h.rev
  by_cases h1 : r4 = k1
  · subst r4
    exact win45624 R d23 d12.symm d02.symm d24 d25 d26 d13.symm d03.symm d34 d35 d36 d01.symm d14 d15 d16 d04 d05 d06 d45 d46 d56 h.rev.flipU
  by_cases h2 : r4 = k2
  · subst r4
    exact h.legal.2.2.2.2.2.2.2.1 rfl
  by_cases h3 : r4 = k3
  · subst r4
    exact h.legal.2.2.2.2.2.2.2.2 rfl
  by_cases h4 : r4 = k4
  · subst r4
    exact h.legal.2.2.2.2.1 rfl
  by_cases h5 : r4 = k5
  · subst r4
    exact win45645 R d01 d02 d03 d04 d05 d06 d12 d13 d14 d15 d16 d23 d24 d25 d26 d34 d35 d36 d45 d46 d56 h
  by_cases h6 : r4 = k6
  · subst r4
    exact h.legal.2.2.2.1 rfl
  let k7 := r4
  have d07 : k0 ≠ k7 := Ne.symm h0
  have d17 : k1 ≠ k7 := Ne.symm h1
  have d27 : k2 ≠ k7 := Ne.symm h2
  have d37 : k3 ≠ k7 := Ne.symm h3
  have d47 : k4 ≠ k7 := Ne.symm h4
  have d57 : k5 ≠ k7 := Ne.symm h5
  have d67 : k6 ≠ k7 := Ne.symm h6
  exact win45647 R d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 h

private theorem split4562 (R : Rules V D) {k0 k1 k2 k3 k4 k5 k6 r4 : Fin D}
    (d01 : k0 ≠ k1) (d02 : k0 ≠ k2) (d03 : k0 ≠ k3) (d04 : k0 ≠ k4) (d05 : k0 ≠ k5) (d06 : k0 ≠ k6) (d12 : k1 ≠ k2) (d13 : k1 ≠ k3) (d14 : k1 ≠ k4) (d15 : k1 ≠ k5) (d16 : k1 ≠ k6) (d23 : k2 ≠ k3) (d24 : k2 ≠ k4) (d25 : k2 ≠ k5) (d26 : k2 ≠ k6) (d34 : k3 ≠ k4) (d35 : k3 ≠ k5) (d36 : k3 ≠ k6) (d45 : k4 ≠ k5) (d46 : k4 ≠ k6) (d56 : k5 ≠ k6)
    (h : Bad V k4 k5 k6 k2 r4 k0 k1 k2 k3) : False := by
  by_cases h0 : r4 = k0
  · subst r4
    exact win45620 R d01 d02 d03 d04 d05 d06 d12 d13 d14 d15 d16 d23 d24 d25 d26 d34 d35 d36 d45 d46 d56 h
  by_cases h1 : r4 = k1
  · subst r4
    exact win45620 R d01.symm d12 d13 d14 d15 d16 d02 d03 d04 d05 d06 d23 d24 d25 d26 d34 d35 d36 d45 d46 d56 h.flipT
  by_cases h2 : r4 = k2
  · subst r4
    exact h.legal.2.2.2.2.1 rfl
  by_cases h3 : r4 = k3
  · subst r4
    exact h.legal.2.2.2.2.2.2.2.2 rfl
  by_cases h4 : r4 = k4
  · subst r4
    exact win45624 R d01 d02 d03 d04 d05 d06 d12 d13 d14 d15 d16 d23 d24 d25 d26 d34 d35 d36 d45 d46 d56 h
  by_cases h5 : r4 = k5
  · subst r4
    exact win45625 R d01 d02 d03 d04 d05 d06 d12 d13 d14 d15 d16 d23 d24 d25 d26 d34 d35 d36 d45 d46 d56 h
  by_cases h6 : r4 = k6
  · subst r4
    exact h.legal.2.2.2.1 rfl
  let k7 := r4
  have d07 : k0 ≠ k7 := Ne.symm h0
  have d17 : k1 ≠ k7 := Ne.symm h1
  have d27 : k2 ≠ k7 := Ne.symm h2
  have d37 : k3 ≠ k7 := Ne.symm h3
  have d47 : k4 ≠ k7 := Ne.symm h4
  have d57 : k5 ≠ k7 := Ne.symm h5
  have d67 : k6 ≠ k7 := Ne.symm h6
  exact win45627 R d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 h

private theorem split4546 (R : Rules V D) {k0 k1 k2 k3 k4 k5 k6 r4 : Fin D}
    (d01 : k0 ≠ k1) (d02 : k0 ≠ k2) (d03 : k0 ≠ k3) (d04 : k0 ≠ k4) (d05 : k0 ≠ k5) (d06 : k0 ≠ k6) (d12 : k1 ≠ k2) (d13 : k1 ≠ k3) (d14 : k1 ≠ k4) (d15 : k1 ≠ k5) (d16 : k1 ≠ k6) (d23 : k2 ≠ k3) (d24 : k2 ≠ k4) (d25 : k2 ≠ k5) (d26 : k2 ≠ k6) (d34 : k3 ≠ k4) (d35 : k3 ≠ k5) (d36 : k3 ≠ k6) (d45 : k4 ≠ k5) (d46 : k4 ≠ k6) (d56 : k5 ≠ k6)
    (h : Bad V k4 k5 k4 k6 r4 k0 k1 k2 k3) : False := by
  by_cases h0 : r4 = k0
  · subst r4
    exact win45426 R d23 d02.symm d12.symm d24 d25 d26 d03.symm d13.symm d34 d35 d36 d01 d04 d05 d06 d14 d15 d16 d45 d46 d56 h.rev
  by_cases h1 : r4 = k1
  · subst r4
    exact win45426 R d23 d12.symm d02.symm d24 d25 d26 d13.symm d03.symm d34 d35 d36 d01.symm d14 d15 d16 d04 d05 d06 d45 d46 d56 h.rev.flipU
  by_cases h2 : r4 = k2
  · subst r4
    exact h.legal.2.2.2.2.2.2.2.1 rfl
  by_cases h3 : r4 = k3
  · subst r4
    exact h.legal.2.2.2.2.2.2.2.2 rfl
  by_cases h4 : r4 = k4
  · subst r4
    exact h.legal.2.2.2.1 rfl
  by_cases h5 : r4 = k5
  · subst r4
    exact win45456 R d23 d02.symm d12.symm d24 d25 d26 d03.symm d13.symm d34 d35 d36 d01 d04 d05 d06 d14 d15 d16 d45 d46 d56 h.rev
  by_cases h6 : r4 = k6
  · subst r4
    exact h.legal.2.2.2.2.1 rfl
  let k7 := r4
  have d07 : k0 ≠ k7 := Ne.symm h0
  have d17 : k1 ≠ k7 := Ne.symm h1
  have d27 : k2 ≠ k7 := Ne.symm h2
  have d37 : k3 ≠ k7 := Ne.symm h3
  have d47 : k4 ≠ k7 := Ne.symm h4
  have d57 : k5 ≠ k7 := Ne.symm h5
  have d67 : k6 ≠ k7 := Ne.symm h6
  exact win45467 R d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 h

private theorem split4545 (R : Rules V D) {k0 k1 k2 k3 k4 k5 r4 : Fin D}
    (d01 : k0 ≠ k1) (d02 : k0 ≠ k2) (d03 : k0 ≠ k3) (d04 : k0 ≠ k4) (d05 : k0 ≠ k5) (d12 : k1 ≠ k2) (d13 : k1 ≠ k3) (d14 : k1 ≠ k4) (d15 : k1 ≠ k5) (d23 : k2 ≠ k3) (d24 : k2 ≠ k4) (d25 : k2 ≠ k5) (d34 : k3 ≠ k4) (d35 : k3 ≠ k5) (d45 : k4 ≠ k5)
    (h : Bad V k4 k5 k4 k5 r4 k0 k1 k2 k3) : False := by
  by_cases h0 : r4 = k0
  · subst r4
    exact win45425 R d23 d02.symm d12.symm d24 d25 d03.symm d13.symm d34 d35 d01 d04 d05 d14 d15 d45 h.rev
  by_cases h1 : r4 = k1
  · subst r4
    exact win45425 R d23 d12.symm d02.symm d24 d25 d13.symm d03.symm d34 d35 d01.symm d14 d15 d04 d05 d45 h.rev.flipU
  by_cases h2 : r4 = k2
  · subst r4
    exact h.legal.2.2.2.2.2.2.2.1 rfl
  by_cases h3 : r4 = k3
  · subst r4
    exact h.legal.2.2.2.2.2.2.2.2 rfl
  by_cases h4 : r4 = k4
  · subst r4
    exact h.legal.2.2.2.1 rfl
  by_cases h5 : r4 = k5
  · subst r4
    exact h.legal.2.2.2.2.1 rfl
  let k6 := r4
  have d06 : k0 ≠ k6 := Ne.symm h0
  have d16 : k1 ≠ k6 := Ne.symm h1
  have d26 : k2 ≠ k6 := Ne.symm h2
  have d36 : k3 ≠ k6 := Ne.symm h3
  have d46 : k4 ≠ k6 := Ne.symm h4
  have d56 : k5 ≠ k6 := Ne.symm h5
  exact win45456 R d01 d02 d03 d04 d05 d06 d12 d13 d14 d15 d16 d23 d24 d25 d26 d34 d35 d36 d45 d46 d56 h

private theorem split4542 (R : Rules V D) {k0 k1 k2 k3 k4 k5 r4 : Fin D}
    (d01 : k0 ≠ k1) (d02 : k0 ≠ k2) (d03 : k0 ≠ k3) (d04 : k0 ≠ k4) (d05 : k0 ≠ k5) (d12 : k1 ≠ k2) (d13 : k1 ≠ k3) (d14 : k1 ≠ k4) (d15 : k1 ≠ k5) (d23 : k2 ≠ k3) (d24 : k2 ≠ k4) (d25 : k2 ≠ k5) (d34 : k3 ≠ k4) (d35 : k3 ≠ k5) (d45 : k4 ≠ k5)
    (h : Bad V k4 k5 k4 k2 r4 k0 k1 k2 k3) : False := by
  by_cases h0 : r4 = k0
  · subst r4
    exact win45420 R d01 d02 d03 d04 d05 d12 d13 d14 d15 d23 d24 d25 d34 d35 d45 h
  by_cases h1 : r4 = k1
  · subst r4
    exact win45420 R d01.symm d12 d13 d14 d15 d02 d03 d04 d05 d23 d24 d25 d34 d35 d45 h.flipT
  by_cases h2 : r4 = k2
  · subst r4
    exact h.legal.2.2.2.2.1 rfl
  by_cases h3 : r4 = k3
  · subst r4
    exact h.legal.2.2.2.2.2.2.2.2 rfl
  by_cases h4 : r4 = k4
  · subst r4
    exact h.legal.2.2.2.1 rfl
  by_cases h5 : r4 = k5
  · subst r4
    exact win45425 R d01 d02 d03 d04 d05 d12 d13 d14 d15 d23 d24 d25 d34 d35 d45 h
  let k6 := r4
  have d06 : k0 ≠ k6 := Ne.symm h0
  have d16 : k1 ≠ k6 := Ne.symm h1
  have d26 : k2 ≠ k6 := Ne.symm h2
  have d36 : k3 ≠ k6 := Ne.symm h3
  have d46 : k4 ≠ k6 := Ne.symm h4
  have d56 : k5 ≠ k6 := Ne.symm h5
  exact win45426 R d01 d02 d03 d04 d05 d06 d12 d13 d14 d15 d16 d23 d24 d25 d26 d34 d35 d36 d45 d46 d56 h

private theorem split4506 (R : Rules V D) {k0 k1 k2 k3 k4 k5 k6 r4 : Fin D}
    (d01 : k0 ≠ k1) (d02 : k0 ≠ k2) (d03 : k0 ≠ k3) (d04 : k0 ≠ k4) (d05 : k0 ≠ k5) (d06 : k0 ≠ k6) (d12 : k1 ≠ k2) (d13 : k1 ≠ k3) (d14 : k1 ≠ k4) (d15 : k1 ≠ k5) (d16 : k1 ≠ k6) (d23 : k2 ≠ k3) (d24 : k2 ≠ k4) (d25 : k2 ≠ k5) (d26 : k2 ≠ k6) (d34 : k3 ≠ k4) (d35 : k3 ≠ k5) (d36 : k3 ≠ k6) (d45 : k4 ≠ k5) (d46 : k4 ≠ k6) (d56 : k5 ≠ k6)
    (h : Bad V k4 k5 k0 k6 r4 k0 k1 k2 k3) : False := by
  by_cases h0 : r4 = k0
  · subst r4
    exact h.legal.2.2.2.1 rfl
  by_cases h1 : r4 = k1
  · subst r4
    exact win45061 R d01 d02 d03 d04 d05 d06 d12 d13 d14 d15 d16 d23 d24 d25 d26 d34 d35 d36 d45 d46 d56 h
  by_cases h2 : r4 = k2
  · subst r4
    exact h.legal.2.2.2.2.2.2.2.1 rfl
  by_cases h3 : r4 = k3
  · subst r4
    exact h.legal.2.2.2.2.2.2.2.2 rfl
  by_cases h4 : r4 = k4
  · subst r4
    exact win45064 R d01 d02 d03 d04 d05 d06 d12 d13 d14 d15 d16 d23 d24 d25 d26 d34 d35 d36 d45 d46 d56 h
  by_cases h5 : r4 = k5
  · subst r4
    exact win45065 R d01 d02 d03 d04 d05 d06 d12 d13 d14 d15 d16 d23 d24 d25 d26 d34 d35 d36 d45 d46 d56 h
  by_cases h6 : r4 = k6
  · subst r4
    exact h.legal.2.2.2.2.1 rfl
  let k7 := r4
  have d07 : k0 ≠ k7 := Ne.symm h0
  have d17 : k1 ≠ k7 := Ne.symm h1
  have d27 : k2 ≠ k7 := Ne.symm h2
  have d37 : k3 ≠ k7 := Ne.symm h3
  have d47 : k4 ≠ k7 := Ne.symm h4
  have d57 : k5 ≠ k7 := Ne.symm h5
  have d67 : k6 ≠ k7 := Ne.symm h6
  exact win45067 R d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 h

private theorem split4505 (R : Rules V D) {k0 k1 k2 k3 k4 k5 r4 : Fin D}
    (d01 : k0 ≠ k1) (d02 : k0 ≠ k2) (d03 : k0 ≠ k3) (d04 : k0 ≠ k4) (d05 : k0 ≠ k5) (d12 : k1 ≠ k2) (d13 : k1 ≠ k3) (d14 : k1 ≠ k4) (d15 : k1 ≠ k5) (d23 : k2 ≠ k3) (d24 : k2 ≠ k4) (d25 : k2 ≠ k5) (d34 : k3 ≠ k4) (d35 : k3 ≠ k5) (d45 : k4 ≠ k5)
    (h : Bad V k4 k5 k0 k5 r4 k0 k1 k2 k3) : False := by
  by_cases h0 : r4 = k0
  · subst r4
    exact h.legal.2.2.2.1 rfl
  by_cases h1 : r4 = k1
  · subst r4
    exact win45051 R d01 d02 d03 d04 d05 d12 d13 d14 d15 d23 d24 d25 d34 d35 d45 h
  by_cases h2 : r4 = k2
  · subst r4
    exact h.legal.2.2.2.2.2.2.2.1 rfl
  by_cases h3 : r4 = k3
  · subst r4
    exact h.legal.2.2.2.2.2.2.2.2 rfl
  by_cases h4 : r4 = k4
  · subst r4
    exact win45054 R d01 d02 d03 d04 d05 d12 d13 d14 d15 d23 d24 d25 d34 d35 d45 h
  by_cases h5 : r4 = k5
  · subst r4
    exact h.legal.2.2.2.2.1 rfl
  let k6 := r4
  have d06 : k0 ≠ k6 := Ne.symm h0
  have d16 : k1 ≠ k6 := Ne.symm h1
  have d26 : k2 ≠ k6 := Ne.symm h2
  have d36 : k3 ≠ k6 := Ne.symm h3
  have d46 : k4 ≠ k6 := Ne.symm h4
  have d56 : k5 ≠ k6 := Ne.symm h5
  exact win45056 R d01 d02 d03 d04 d05 d06 d12 d13 d14 d15 d16 d23 d24 d25 d26 d34 d35 d36 d45 d46 d56 h

private theorem split4504 (R : Rules V D) {k0 k1 k2 k3 k4 k5 r4 : Fin D}
    (d01 : k0 ≠ k1) (d02 : k0 ≠ k2) (d03 : k0 ≠ k3) (d04 : k0 ≠ k4) (d05 : k0 ≠ k5) (d12 : k1 ≠ k2) (d13 : k1 ≠ k3) (d14 : k1 ≠ k4) (d15 : k1 ≠ k5) (d23 : k2 ≠ k3) (d24 : k2 ≠ k4) (d25 : k2 ≠ k5) (d34 : k3 ≠ k4) (d35 : k3 ≠ k5) (d45 : k4 ≠ k5)
    (h : Bad V k4 k5 k0 k4 r4 k0 k1 k2 k3) : False := by
  by_cases h0 : r4 = k0
  · subst r4
    exact h.legal.2.2.2.1 rfl
  by_cases h1 : r4 = k1
  · subst r4
    exact win45041 R d01 d02 d03 d04 d05 d12 d13 d14 d15 d23 d24 d25 d34 d35 d45 h
  by_cases h2 : r4 = k2
  · subst r4
    exact h.legal.2.2.2.2.2.2.2.1 rfl
  by_cases h3 : r4 = k3
  · subst r4
    exact h.legal.2.2.2.2.2.2.2.2 rfl
  by_cases h4 : r4 = k4
  · subst r4
    exact h.legal.2.2.2.2.1 rfl
  by_cases h5 : r4 = k5
  · subst r4
    exact win45045 R d01 d02 d03 d04 d05 d12 d13 d14 d15 d23 d24 d25 d34 d35 d45 h
  let k6 := r4
  have d06 : k0 ≠ k6 := Ne.symm h0
  have d16 : k1 ≠ k6 := Ne.symm h1
  have d26 : k2 ≠ k6 := Ne.symm h2
  have d36 : k3 ≠ k6 := Ne.symm h3
  have d46 : k4 ≠ k6 := Ne.symm h4
  have d56 : k5 ≠ k6 := Ne.symm h5
  exact win45046 R d01 d02 d03 d04 d05 d06 d12 d13 d14 d15 d16 d23 d24 d25 d26 d34 d35 d36 d45 d46 d56 h

private theorem split4502 (R : Rules V D) {k0 k1 k2 k3 k4 k5 r4 : Fin D}
    (d01 : k0 ≠ k1) (d02 : k0 ≠ k2) (d03 : k0 ≠ k3) (d04 : k0 ≠ k4) (d05 : k0 ≠ k5) (d12 : k1 ≠ k2) (d13 : k1 ≠ k3) (d14 : k1 ≠ k4) (d15 : k1 ≠ k5) (d23 : k2 ≠ k3) (d24 : k2 ≠ k4) (d25 : k2 ≠ k5) (d34 : k3 ≠ k4) (d35 : k3 ≠ k5) (d45 : k4 ≠ k5)
    (h : Bad V k4 k5 k0 k2 r4 k0 k1 k2 k3) : False := by
  by_cases h0 : r4 = k0
  · subst r4
    exact h.legal.2.2.2.1 rfl
  by_cases h1 : r4 = k1
  · subst r4
    exact win45021 R d01 d02 d03 d04 d05 d12 d13 d14 d15 d23 d24 d25 d34 d35 d45 h
  by_cases h2 : r4 = k2
  · subst r4
    exact h.legal.2.2.2.2.1 rfl
  by_cases h3 : r4 = k3
  · subst r4
    exact h.legal.2.2.2.2.2.2.2.2 rfl
  by_cases h4 : r4 = k4
  · subst r4
    exact win45024 R d01 d02 d03 d04 d05 d12 d13 d14 d15 d23 d24 d25 d34 d35 d45 h
  by_cases h5 : r4 = k5
  · subst r4
    exact win45025 R d01 d02 d03 d04 d05 d12 d13 d14 d15 d23 d24 d25 d34 d35 d45 h
  let k6 := r4
  have d06 : k0 ≠ k6 := Ne.symm h0
  have d16 : k1 ≠ k6 := Ne.symm h1
  have d26 : k2 ≠ k6 := Ne.symm h2
  have d36 : k3 ≠ k6 := Ne.symm h3
  have d46 : k4 ≠ k6 := Ne.symm h4
  have d56 : k5 ≠ k6 := Ne.symm h5
  exact win45026 R d01 d02 d03 d04 d05 d06 d12 d13 d14 d15 d16 d23 d24 d25 d26 d34 d35 d36 d45 d46 d56 h

private theorem split4056 (R : Rules V D) {k0 k1 k2 k3 k4 k5 k6 r4 : Fin D}
    (d01 : k0 ≠ k1) (d02 : k0 ≠ k2) (d03 : k0 ≠ k3) (d04 : k0 ≠ k4) (d05 : k0 ≠ k5) (d06 : k0 ≠ k6) (d12 : k1 ≠ k2) (d13 : k1 ≠ k3) (d14 : k1 ≠ k4) (d15 : k1 ≠ k5) (d16 : k1 ≠ k6) (d23 : k2 ≠ k3) (d24 : k2 ≠ k4) (d25 : k2 ≠ k5) (d26 : k2 ≠ k6) (d34 : k3 ≠ k4) (d35 : k3 ≠ k5) (d36 : k3 ≠ k6) (d45 : k4 ≠ k5) (d46 : k4 ≠ k6) (d56 : k5 ≠ k6)
    (h : Bad V k4 k0 k5 k6 r4 k0 k1 k2 k3) : False := by
  by_cases h0 : r4 = k0
  · subst r4
    exact win40560 R d01 d02 d03 d04 d05 d06 d12 d13 d14 d15 d16 d23 d24 d25 d26 d34 d35 d36 d45 d46 d56 h
  by_cases h1 : r4 = k1
  · subst r4
    exact win40561 R d01 d02 d03 d04 d05 d06 d12 d13 d14 d15 d16 d23 d24 d25 d26 d34 d35 d36 d45 d46 d56 h
  by_cases h2 : r4 = k2
  · subst r4
    exact h.legal.2.2.2.2.2.2.2.1 rfl
  by_cases h3 : r4 = k3
  · subst r4
    exact h.legal.2.2.2.2.2.2.2.2 rfl
  by_cases h4 : r4 = k4
  · subst r4
    exact win40564 R d01 d02 d03 d04 d05 d06 d12 d13 d14 d15 d16 d23 d24 d25 d26 d34 d35 d36 d45 d46 d56 h
  by_cases h5 : r4 = k5
  · subst r4
    exact h.legal.2.2.2.1 rfl
  by_cases h6 : r4 = k6
  · subst r4
    exact h.legal.2.2.2.2.1 rfl
  let k7 := r4
  have d07 : k0 ≠ k7 := Ne.symm h0
  have d17 : k1 ≠ k7 := Ne.symm h1
  have d27 : k2 ≠ k7 := Ne.symm h2
  have d37 : k3 ≠ k7 := Ne.symm h3
  have d47 : k4 ≠ k7 := Ne.symm h4
  have d57 : k5 ≠ k7 := Ne.symm h5
  have d67 : k6 ≠ k7 := Ne.symm h6
  exact win40567 R d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 h

private theorem split4054 (R : Rules V D) {k0 k1 k2 k3 k4 k5 r4 : Fin D}
    (d01 : k0 ≠ k1) (d02 : k0 ≠ k2) (d03 : k0 ≠ k3) (d04 : k0 ≠ k4) (d05 : k0 ≠ k5) (d12 : k1 ≠ k2) (d13 : k1 ≠ k3) (d14 : k1 ≠ k4) (d15 : k1 ≠ k5) (d23 : k2 ≠ k3) (d24 : k2 ≠ k4) (d25 : k2 ≠ k5) (d34 : k3 ≠ k4) (d35 : k3 ≠ k5) (d45 : k4 ≠ k5)
    (h : Bad V k4 k0 k5 k4 r4 k0 k1 k2 k3) : False := by
  by_cases h0 : r4 = k0
  · subst r4
    exact win40540 R d01 d02 d03 d04 d05 d12 d13 d14 d15 d23 d24 d25 d34 d35 d45 h
  by_cases h1 : r4 = k1
  · subst r4
    exact win40541 R d01 d02 d03 d04 d05 d12 d13 d14 d15 d23 d24 d25 d34 d35 d45 h
  by_cases h2 : r4 = k2
  · subst r4
    exact h.legal.2.2.2.2.2.2.2.1 rfl
  by_cases h3 : r4 = k3
  · subst r4
    exact h.legal.2.2.2.2.2.2.2.2 rfl
  by_cases h4 : r4 = k4
  · subst r4
    exact h.legal.2.2.2.2.1 rfl
  by_cases h5 : r4 = k5
  · subst r4
    exact h.legal.2.2.2.1 rfl
  let k6 := r4
  have d06 : k0 ≠ k6 := Ne.symm h0
  have d16 : k1 ≠ k6 := Ne.symm h1
  have d26 : k2 ≠ k6 := Ne.symm h2
  have d36 : k3 ≠ k6 := Ne.symm h3
  have d46 : k4 ≠ k6 := Ne.symm h4
  have d56 : k5 ≠ k6 := Ne.symm h5
  exact win40546 R d01 d02 d03 d04 d05 d06 d12 d13 d14 d15 d16 d23 d24 d25 d26 d34 d35 d36 d45 d46 d56 h

private theorem split4052 (R : Rules V D) {k0 k1 k2 k3 k4 k5 r4 : Fin D}
    (d01 : k0 ≠ k1) (d02 : k0 ≠ k2) (d03 : k0 ≠ k3) (d04 : k0 ≠ k4) (d05 : k0 ≠ k5) (d12 : k1 ≠ k2) (d13 : k1 ≠ k3) (d14 : k1 ≠ k4) (d15 : k1 ≠ k5) (d23 : k2 ≠ k3) (d24 : k2 ≠ k4) (d25 : k2 ≠ k5) (d34 : k3 ≠ k4) (d35 : k3 ≠ k5) (d45 : k4 ≠ k5)
    (h : Bad V k4 k0 k5 k2 r4 k0 k1 k2 k3) : False := by
  by_cases h0 : r4 = k0
  · subst r4
    exact win40520 R d01 d02 d03 d04 d05 d12 d13 d14 d15 d23 d24 d25 d34 d35 d45 h
  by_cases h1 : r4 = k1
  · subst r4
    exact win40521 R d01 d02 d03 d04 d05 d12 d13 d14 d15 d23 d24 d25 d34 d35 d45 h
  by_cases h2 : r4 = k2
  · subst r4
    exact h.legal.2.2.2.2.1 rfl
  by_cases h3 : r4 = k3
  · subst r4
    exact h.legal.2.2.2.2.2.2.2.2 rfl
  by_cases h4 : r4 = k4
  · subst r4
    exact win40524 R d01 d02 d03 d04 d05 d12 d13 d14 d15 d23 d24 d25 d34 d35 d45 h
  by_cases h5 : r4 = k5
  · subst r4
    exact h.legal.2.2.2.1 rfl
  let k6 := r4
  have d06 : k0 ≠ k6 := Ne.symm h0
  have d16 : k1 ≠ k6 := Ne.symm h1
  have d26 : k2 ≠ k6 := Ne.symm h2
  have d36 : k3 ≠ k6 := Ne.symm h3
  have d46 : k4 ≠ k6 := Ne.symm h4
  have d56 : k5 ≠ k6 := Ne.symm h5
  exact win40526 R d01 d02 d03 d04 d05 d06 d12 d13 d14 d15 d16 d23 d24 d25 d26 d34 d35 d36 d45 d46 d56 h

private theorem split4045 (R : Rules V D) {k0 k1 k2 k3 k4 k5 r4 : Fin D}
    (d01 : k0 ≠ k1) (d02 : k0 ≠ k2) (d03 : k0 ≠ k3) (d04 : k0 ≠ k4) (d05 : k0 ≠ k5) (d12 : k1 ≠ k2) (d13 : k1 ≠ k3) (d14 : k1 ≠ k4) (d15 : k1 ≠ k5) (d23 : k2 ≠ k3) (d24 : k2 ≠ k4) (d25 : k2 ≠ k5) (d34 : k3 ≠ k4) (d35 : k3 ≠ k5) (d45 : k4 ≠ k5)
    (h : Bad V k4 k0 k4 k5 r4 k0 k1 k2 k3) : False := by
  by_cases h0 : r4 = k0
  · subst r4
    exact win40450 R d01 d02 d03 d04 d05 d12 d13 d14 d15 d23 d24 d25 d34 d35 d45 h
  by_cases h1 : r4 = k1
  · subst r4
    exact win40451 R d01 d02 d03 d04 d05 d12 d13 d14 d15 d23 d24 d25 d34 d35 d45 h
  by_cases h2 : r4 = k2
  · subst r4
    exact h.legal.2.2.2.2.2.2.2.1 rfl
  by_cases h3 : r4 = k3
  · subst r4
    exact h.legal.2.2.2.2.2.2.2.2 rfl
  by_cases h4 : r4 = k4
  · subst r4
    exact h.legal.2.2.2.1 rfl
  by_cases h5 : r4 = k5
  · subst r4
    exact h.legal.2.2.2.2.1 rfl
  let k6 := r4
  have d06 : k0 ≠ k6 := Ne.symm h0
  have d16 : k1 ≠ k6 := Ne.symm h1
  have d26 : k2 ≠ k6 := Ne.symm h2
  have d36 : k3 ≠ k6 := Ne.symm h3
  have d46 : k4 ≠ k6 := Ne.symm h4
  have d56 : k5 ≠ k6 := Ne.symm h5
  exact win40456 R d01 d02 d03 d04 d05 d06 d12 d13 d14 d15 d16 d23 d24 d25 d26 d34 d35 d36 d45 d46 d56 h

private theorem split4042 (R : Rules V D) {k0 k1 k2 k3 k4 r4 : Fin D}
    (d01 : k0 ≠ k1) (d02 : k0 ≠ k2) (d03 : k0 ≠ k3) (d04 : k0 ≠ k4) (d12 : k1 ≠ k2) (d13 : k1 ≠ k3) (d14 : k1 ≠ k4) (d23 : k2 ≠ k3) (d24 : k2 ≠ k4) (d34 : k3 ≠ k4)
    (h : Bad V k4 k0 k4 k2 r4 k0 k1 k2 k3) : False := by
  by_cases h0 : r4 = k0
  · subst r4
    exact win40420 R d01 d02 d03 d04 d12 d13 d14 d23 d24 d34 h
  by_cases h1 : r4 = k1
  · subst r4
    exact win40421 R d01 d02 d03 d04 d12 d13 d14 d23 d24 d34 h
  by_cases h2 : r4 = k2
  · subst r4
    exact h.legal.2.2.2.2.1 rfl
  by_cases h3 : r4 = k3
  · subst r4
    exact h.legal.2.2.2.2.2.2.2.2 rfl
  by_cases h4 : r4 = k4
  · subst r4
    exact h.legal.2.2.2.1 rfl
  let k5 := r4
  have d05 : k0 ≠ k5 := Ne.symm h0
  have d15 : k1 ≠ k5 := Ne.symm h1
  have d25 : k2 ≠ k5 := Ne.symm h2
  have d35 : k3 ≠ k5 := Ne.symm h3
  have d45 : k4 ≠ k5 := Ne.symm h4
  exact win40425 R d01 d02 d03 d04 d05 d12 d13 d14 d15 d23 d24 d25 d34 d35 d45 h

private theorem split4025 (R : Rules V D) {k0 k1 k2 k3 k4 k5 r4 : Fin D}
    (d01 : k0 ≠ k1) (d02 : k0 ≠ k2) (d03 : k0 ≠ k3) (d04 : k0 ≠ k4) (d05 : k0 ≠ k5) (d12 : k1 ≠ k2) (d13 : k1 ≠ k3) (d14 : k1 ≠ k4) (d15 : k1 ≠ k5) (d23 : k2 ≠ k3) (d24 : k2 ≠ k4) (d25 : k2 ≠ k5) (d34 : k3 ≠ k4) (d35 : k3 ≠ k5) (d45 : k4 ≠ k5)
    (h : Bad V k4 k0 k2 k5 r4 k0 k1 k2 k3) : False := by
  by_cases h0 : r4 = k0
  · subst r4
    exact win40250 R d01 d02 d03 d04 d05 d12 d13 d14 d15 d23 d24 d25 d34 d35 d45 h
  by_cases h1 : r4 = k1
  · subst r4
    exact win40251 R d01 d02 d03 d04 d05 d12 d13 d14 d15 d23 d24 d25 d34 d35 d45 h
  by_cases h2 : r4 = k2
  · subst r4
    exact h.legal.2.2.2.1 rfl
  by_cases h3 : r4 = k3
  · subst r4
    exact h.legal.2.2.2.2.2.2.2.2 rfl
  by_cases h4 : r4 = k4
  · subst r4
    exact win40254 R d01 d02 d03 d04 d05 d12 d13 d14 d15 d23 d24 d25 d34 d35 d45 h
  by_cases h5 : r4 = k5
  · subst r4
    exact h.legal.2.2.2.2.1 rfl
  let k6 := r4
  have d06 : k0 ≠ k6 := Ne.symm h0
  have d16 : k1 ≠ k6 := Ne.symm h1
  have d26 : k2 ≠ k6 := Ne.symm h2
  have d36 : k3 ≠ k6 := Ne.symm h3
  have d46 : k4 ≠ k6 := Ne.symm h4
  have d56 : k5 ≠ k6 := Ne.symm h5
  exact win40256 R d01 d02 d03 d04 d05 d06 d12 d13 d14 d15 d16 d23 d24 d25 d26 d34 d35 d36 d45 d46 d56 h

private theorem split4024 (R : Rules V D) {k0 k1 k2 k3 k4 r4 : Fin D}
    (d01 : k0 ≠ k1) (d02 : k0 ≠ k2) (d03 : k0 ≠ k3) (d04 : k0 ≠ k4) (d12 : k1 ≠ k2) (d13 : k1 ≠ k3) (d14 : k1 ≠ k4) (d23 : k2 ≠ k3) (d24 : k2 ≠ k4) (d34 : k3 ≠ k4)
    (h : Bad V k4 k0 k2 k4 r4 k0 k1 k2 k3) : False := by
  by_cases h0 : r4 = k0
  · subst r4
    exact win40240 R d01 d02 d03 d04 d12 d13 d14 d23 d24 d34 h
  by_cases h1 : r4 = k1
  · subst r4
    exact win40241 R d01 d02 d03 d04 d12 d13 d14 d23 d24 d34 h
  by_cases h2 : r4 = k2
  · subst r4
    exact h.legal.2.2.2.1 rfl
  by_cases h3 : r4 = k3
  · subst r4
    exact h.legal.2.2.2.2.2.2.2.2 rfl
  by_cases h4 : r4 = k4
  · subst r4
    exact h.legal.2.2.2.2.1 rfl
  let k5 := r4
  have d05 : k0 ≠ k5 := Ne.symm h0
  have d15 : k1 ≠ k5 := Ne.symm h1
  have d25 : k2 ≠ k5 := Ne.symm h2
  have d35 : k3 ≠ k5 := Ne.symm h3
  have d45 : k4 ≠ k5 := Ne.symm h4
  exact win40245 R d01 d02 d03 d04 d05 d12 d13 d14 d15 d23 d24 d25 d34 d35 d45 h

private theorem split4023 (R : Rules V D) {k0 k1 k2 k3 k4 r4 : Fin D}
    (d01 : k0 ≠ k1) (d02 : k0 ≠ k2) (d03 : k0 ≠ k3) (d04 : k0 ≠ k4) (d12 : k1 ≠ k2) (d13 : k1 ≠ k3) (d14 : k1 ≠ k4) (d23 : k2 ≠ k3) (d24 : k2 ≠ k4) (d34 : k3 ≠ k4)
    (h : Bad V k4 k0 k2 k3 r4 k0 k1 k2 k3) : False := by
  by_cases h0 : r4 = k0
  · subst r4
    exact win40230 R d01 d02 d03 d04 d12 d13 d14 d23 d24 d34 h
  by_cases h1 : r4 = k1
  · subst r4
    exact win40231 R d01 d02 d03 d04 d12 d13 d14 d23 d24 d34 h
  by_cases h2 : r4 = k2
  · subst r4
    exact h.legal.2.2.2.1 rfl
  by_cases h3 : r4 = k3
  · subst r4
    exact h.legal.2.2.2.2.1 rfl
  by_cases h4 : r4 = k4
  · subst r4
    exact win40234 R d01 d02 d03 d04 d12 d13 d14 d23 d24 d34 h
  let k5 := r4
  have d05 : k0 ≠ k5 := Ne.symm h0
  have d15 : k1 ≠ k5 := Ne.symm h1
  have d25 : k2 ≠ k5 := Ne.symm h2
  have d35 : k3 ≠ k5 := Ne.symm h3
  have d45 : k4 ≠ k5 := Ne.symm h4
  exact win40235 R d01 d02 d03 d04 d05 d12 d13 d14 d15 d23 d24 d25 d34 d35 d45 h

private theorem split4015 (R : Rules V D) {k0 k1 k2 k3 k4 k5 r4 : Fin D}
    (d01 : k0 ≠ k1) (d02 : k0 ≠ k2) (d03 : k0 ≠ k3) (d04 : k0 ≠ k4) (d05 : k0 ≠ k5) (d12 : k1 ≠ k2) (d13 : k1 ≠ k3) (d14 : k1 ≠ k4) (d15 : k1 ≠ k5) (d23 : k2 ≠ k3) (d24 : k2 ≠ k4) (d25 : k2 ≠ k5) (d34 : k3 ≠ k4) (d35 : k3 ≠ k5) (d45 : k4 ≠ k5)
    (h : Bad V k4 k0 k1 k5 r4 k0 k1 k2 k3) : False := by
  by_cases h0 : r4 = k0
  · subst r4
    exact win40150 R d01 d02 d03 d04 d05 d12 d13 d14 d15 d23 d24 d25 d34 d35 d45 h
  by_cases h1 : r4 = k1
  · subst r4
    exact h.legal.2.2.2.1 rfl
  by_cases h2 : r4 = k2
  · subst r4
    exact h.legal.2.2.2.2.2.2.2.1 rfl
  by_cases h3 : r4 = k3
  · subst r4
    exact h.legal.2.2.2.2.2.2.2.2 rfl
  by_cases h4 : r4 = k4
  · subst r4
    exact win40154 R d01 d02 d03 d04 d05 d12 d13 d14 d15 d23 d24 d25 d34 d35 d45 h
  by_cases h5 : r4 = k5
  · subst r4
    exact h.legal.2.2.2.2.1 rfl
  let k6 := r4
  have d06 : k0 ≠ k6 := Ne.symm h0
  have d16 : k1 ≠ k6 := Ne.symm h1
  have d26 : k2 ≠ k6 := Ne.symm h2
  have d36 : k3 ≠ k6 := Ne.symm h3
  have d46 : k4 ≠ k6 := Ne.symm h4
  have d56 : k5 ≠ k6 := Ne.symm h5
  exact win40156 R d01 d02 d03 d04 d05 d06 d12 d13 d14 d15 d16 d23 d24 d25 d26 d34 d35 d36 d45 d46 d56 h

private theorem split4014 (R : Rules V D) {k0 k1 k2 k3 k4 r4 : Fin D}
    (d01 : k0 ≠ k1) (d02 : k0 ≠ k2) (d03 : k0 ≠ k3) (d04 : k0 ≠ k4) (d12 : k1 ≠ k2) (d13 : k1 ≠ k3) (d14 : k1 ≠ k4) (d23 : k2 ≠ k3) (d24 : k2 ≠ k4) (d34 : k3 ≠ k4)
    (h : Bad V k4 k0 k1 k4 r4 k0 k1 k2 k3) : False := by
  by_cases h0 : r4 = k0
  · subst r4
    exact win40140 R d01 d02 d03 d04 d12 d13 d14 d23 d24 d34 h
  by_cases h1 : r4 = k1
  · subst r4
    exact h.legal.2.2.2.1 rfl
  by_cases h2 : r4 = k2
  · subst r4
    exact h.legal.2.2.2.2.2.2.2.1 rfl
  by_cases h3 : r4 = k3
  · subst r4
    exact h.legal.2.2.2.2.2.2.2.2 rfl
  by_cases h4 : r4 = k4
  · subst r4
    exact h.legal.2.2.2.2.1 rfl
  let k5 := r4
  have d05 : k0 ≠ k5 := Ne.symm h0
  have d15 : k1 ≠ k5 := Ne.symm h1
  have d25 : k2 ≠ k5 := Ne.symm h2
  have d35 : k3 ≠ k5 := Ne.symm h3
  have d45 : k4 ≠ k5 := Ne.symm h4
  exact win40145 R d01 d02 d03 d04 d05 d12 d13 d14 d15 d23 d24 d25 d34 d35 d45 h

private theorem split4012 (R : Rules V D) {k0 k1 k2 k3 k4 r4 : Fin D}
    (d01 : k0 ≠ k1) (d02 : k0 ≠ k2) (d03 : k0 ≠ k3) (d04 : k0 ≠ k4) (d12 : k1 ≠ k2) (d13 : k1 ≠ k3) (d14 : k1 ≠ k4) (d23 : k2 ≠ k3) (d24 : k2 ≠ k4) (d34 : k3 ≠ k4)
    (h : Bad V k4 k0 k1 k2 r4 k0 k1 k2 k3) : False := by
  by_cases h0 : r4 = k0
  · subst r4
    exact win40120 R d01 d02 d03 d04 d12 d13 d14 d23 d24 d34 h
  by_cases h1 : r4 = k1
  · subst r4
    exact h.legal.2.2.2.1 rfl
  by_cases h2 : r4 = k2
  · subst r4
    exact h.legal.2.2.2.2.1 rfl
  by_cases h3 : r4 = k3
  · subst r4
    exact h.legal.2.2.2.2.2.2.2.2 rfl
  by_cases h4 : r4 = k4
  · subst r4
    exact win40124 R d01 d02 d03 d04 d12 d13 d14 d23 d24 d34 h
  let k5 := r4
  have d05 : k0 ≠ k5 := Ne.symm h0
  have d15 : k1 ≠ k5 := Ne.symm h1
  have d25 : k2 ≠ k5 := Ne.symm h2
  have d35 : k3 ≠ k5 := Ne.symm h3
  have d45 : k4 ≠ k5 := Ne.symm h4
  exact win40125 R d01 d02 d03 d04 d05 d12 d13 d14 d15 d23 d24 d25 d34 d35 d45 h

private theorem split0456 (R : Rules V D) {k0 k1 k2 k3 k4 k5 k6 r4 : Fin D}
    (d01 : k0 ≠ k1) (d02 : k0 ≠ k2) (d03 : k0 ≠ k3) (d04 : k0 ≠ k4) (d05 : k0 ≠ k5) (d06 : k0 ≠ k6) (d12 : k1 ≠ k2) (d13 : k1 ≠ k3) (d14 : k1 ≠ k4) (d15 : k1 ≠ k5) (d16 : k1 ≠ k6) (d23 : k2 ≠ k3) (d24 : k2 ≠ k4) (d25 : k2 ≠ k5) (d26 : k2 ≠ k6) (d34 : k3 ≠ k4) (d35 : k3 ≠ k5) (d36 : k3 ≠ k6) (d45 : k4 ≠ k5) (d46 : k4 ≠ k6) (d56 : k5 ≠ k6)
    (h : Bad V k0 k4 k5 k6 r4 k0 k1 k2 k3) : False := by
  by_cases h0 : r4 = k0
  · subst r4
    exact win04560 R d01 d02 d03 d04 d05 d06 d12 d13 d14 d15 d16 d23 d24 d25 d26 d34 d35 d36 d45 d46 d56 h
  by_cases h1 : r4 = k1
  · subst r4
    exact win04561 R d01 d02 d03 d04 d05 d06 d12 d13 d14 d15 d16 d23 d24 d25 d26 d34 d35 d36 d45 d46 d56 h
  by_cases h2 : r4 = k2
  · subst r4
    exact h.legal.2.2.2.2.2.2.2.1 rfl
  by_cases h3 : r4 = k3
  · subst r4
    exact h.legal.2.2.2.2.2.2.2.2 rfl
  by_cases h4 : r4 = k4
  · subst r4
    exact win04564 R d01 d02 d03 d04 d05 d06 d12 d13 d14 d15 d16 d23 d24 d25 d26 d34 d35 d36 d45 d46 d56 h
  by_cases h5 : r4 = k5
  · subst r4
    exact h.legal.2.2.2.1 rfl
  by_cases h6 : r4 = k6
  · subst r4
    exact h.legal.2.2.2.2.1 rfl
  let k7 := r4
  have d07 : k0 ≠ k7 := Ne.symm h0
  have d17 : k1 ≠ k7 := Ne.symm h1
  have d27 : k2 ≠ k7 := Ne.symm h2
  have d37 : k3 ≠ k7 := Ne.symm h3
  have d47 : k4 ≠ k7 := Ne.symm h4
  have d57 : k5 ≠ k7 := Ne.symm h5
  have d67 : k6 ≠ k7 := Ne.symm h6
  exact win04567 R d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 h

private theorem split0454 (R : Rules V D) {k0 k1 k2 k3 k4 k5 r4 : Fin D}
    (d01 : k0 ≠ k1) (d02 : k0 ≠ k2) (d03 : k0 ≠ k3) (d04 : k0 ≠ k4) (d05 : k0 ≠ k5) (d12 : k1 ≠ k2) (d13 : k1 ≠ k3) (d14 : k1 ≠ k4) (d15 : k1 ≠ k5) (d23 : k2 ≠ k3) (d24 : k2 ≠ k4) (d25 : k2 ≠ k5) (d34 : k3 ≠ k4) (d35 : k3 ≠ k5) (d45 : k4 ≠ k5)
    (h : Bad V k0 k4 k5 k4 r4 k0 k1 k2 k3) : False := by
  by_cases h0 : r4 = k0
  · subst r4
    exact win04540 R d01 d02 d03 d04 d05 d12 d13 d14 d15 d23 d24 d25 d34 d35 d45 h
  by_cases h1 : r4 = k1
  · subst r4
    exact win04541 R d01 d02 d03 d04 d05 d12 d13 d14 d15 d23 d24 d25 d34 d35 d45 h
  by_cases h2 : r4 = k2
  · subst r4
    exact h.legal.2.2.2.2.2.2.2.1 rfl
  by_cases h3 : r4 = k3
  · subst r4
    exact h.legal.2.2.2.2.2.2.2.2 rfl
  by_cases h4 : r4 = k4
  · subst r4
    exact h.legal.2.2.2.2.1 rfl
  by_cases h5 : r4 = k5
  · subst r4
    exact h.legal.2.2.2.1 rfl
  let k6 := r4
  have d06 : k0 ≠ k6 := Ne.symm h0
  have d16 : k1 ≠ k6 := Ne.symm h1
  have d26 : k2 ≠ k6 := Ne.symm h2
  have d36 : k3 ≠ k6 := Ne.symm h3
  have d46 : k4 ≠ k6 := Ne.symm h4
  have d56 : k5 ≠ k6 := Ne.symm h5
  exact win04546 R d01 d02 d03 d04 d05 d06 d12 d13 d14 d15 d16 d23 d24 d25 d26 d34 d35 d36 d45 d46 d56 h

private theorem split0452 (R : Rules V D) {k0 k1 k2 k3 k4 k5 r4 : Fin D}
    (d01 : k0 ≠ k1) (d02 : k0 ≠ k2) (d03 : k0 ≠ k3) (d04 : k0 ≠ k4) (d05 : k0 ≠ k5) (d12 : k1 ≠ k2) (d13 : k1 ≠ k3) (d14 : k1 ≠ k4) (d15 : k1 ≠ k5) (d23 : k2 ≠ k3) (d24 : k2 ≠ k4) (d25 : k2 ≠ k5) (d34 : k3 ≠ k4) (d35 : k3 ≠ k5) (d45 : k4 ≠ k5)
    (h : Bad V k0 k4 k5 k2 r4 k0 k1 k2 k3) : False := by
  by_cases h0 : r4 = k0
  · subst r4
    exact win04520 R d01 d02 d03 d04 d05 d12 d13 d14 d15 d23 d24 d25 d34 d35 d45 h
  by_cases h1 : r4 = k1
  · subst r4
    exact win04521 R d01 d02 d03 d04 d05 d12 d13 d14 d15 d23 d24 d25 d34 d35 d45 h
  by_cases h2 : r4 = k2
  · subst r4
    exact h.legal.2.2.2.2.1 rfl
  by_cases h3 : r4 = k3
  · subst r4
    exact h.legal.2.2.2.2.2.2.2.2 rfl
  by_cases h4 : r4 = k4
  · subst r4
    exact win04524 R d01 d02 d03 d04 d05 d12 d13 d14 d15 d23 d24 d25 d34 d35 d45 h
  by_cases h5 : r4 = k5
  · subst r4
    exact h.legal.2.2.2.1 rfl
  let k6 := r4
  have d06 : k0 ≠ k6 := Ne.symm h0
  have d16 : k1 ≠ k6 := Ne.symm h1
  have d26 : k2 ≠ k6 := Ne.symm h2
  have d36 : k3 ≠ k6 := Ne.symm h3
  have d46 : k4 ≠ k6 := Ne.symm h4
  have d56 : k5 ≠ k6 := Ne.symm h5
  exact win04526 R d01 d02 d03 d04 d05 d06 d12 d13 d14 d15 d16 d23 d24 d25 d26 d34 d35 d36 d45 d46 d56 h

private theorem split0425 (R : Rules V D) {k0 k1 k2 k3 k4 k5 r4 : Fin D}
    (d01 : k0 ≠ k1) (d02 : k0 ≠ k2) (d03 : k0 ≠ k3) (d04 : k0 ≠ k4) (d05 : k0 ≠ k5) (d12 : k1 ≠ k2) (d13 : k1 ≠ k3) (d14 : k1 ≠ k4) (d15 : k1 ≠ k5) (d23 : k2 ≠ k3) (d24 : k2 ≠ k4) (d25 : k2 ≠ k5) (d34 : k3 ≠ k4) (d35 : k3 ≠ k5) (d45 : k4 ≠ k5)
    (h : Bad V k0 k4 k2 k5 r4 k0 k1 k2 k3) : False := by
  by_cases h0 : r4 = k0
  · subst r4
    exact win04250 R d01 d02 d03 d04 d05 d12 d13 d14 d15 d23 d24 d25 d34 d35 d45 h
  by_cases h1 : r4 = k1
  · subst r4
    exact win04251 R d01 d02 d03 d04 d05 d12 d13 d14 d15 d23 d24 d25 d34 d35 d45 h
  by_cases h2 : r4 = k2
  · subst r4
    exact h.legal.2.2.2.1 rfl
  by_cases h3 : r4 = k3
  · subst r4
    exact h.legal.2.2.2.2.2.2.2.2 rfl
  by_cases h4 : r4 = k4
  · subst r4
    exact win04254 R d01 d02 d03 d04 d05 d12 d13 d14 d15 d23 d24 d25 d34 d35 d45 h
  by_cases h5 : r4 = k5
  · subst r4
    exact h.legal.2.2.2.2.1 rfl
  let k6 := r4
  have d06 : k0 ≠ k6 := Ne.symm h0
  have d16 : k1 ≠ k6 := Ne.symm h1
  have d26 : k2 ≠ k6 := Ne.symm h2
  have d36 : k3 ≠ k6 := Ne.symm h3
  have d46 : k4 ≠ k6 := Ne.symm h4
  have d56 : k5 ≠ k6 := Ne.symm h5
  exact win04256 R d01 d02 d03 d04 d05 d06 d12 d13 d14 d15 d16 d23 d24 d25 d26 d34 d35 d36 d45 d46 d56 h

private theorem split0424 (R : Rules V D) {k0 k1 k2 k3 k4 r4 : Fin D}
    (d01 : k0 ≠ k1) (d02 : k0 ≠ k2) (d03 : k0 ≠ k3) (d04 : k0 ≠ k4) (d12 : k1 ≠ k2) (d13 : k1 ≠ k3) (d14 : k1 ≠ k4) (d23 : k2 ≠ k3) (d24 : k2 ≠ k4) (d34 : k3 ≠ k4)
    (h : Bad V k0 k4 k2 k4 r4 k0 k1 k2 k3) : False := by
  by_cases h0 : r4 = k0
  · subst r4
    exact win04240 R d01 d02 d03 d04 d12 d13 d14 d23 d24 d34 h
  by_cases h1 : r4 = k1
  · subst r4
    exact win04241 R d01 d02 d03 d04 d12 d13 d14 d23 d24 d34 h
  by_cases h2 : r4 = k2
  · subst r4
    exact h.legal.2.2.2.1 rfl
  by_cases h3 : r4 = k3
  · subst r4
    exact h.legal.2.2.2.2.2.2.2.2 rfl
  by_cases h4 : r4 = k4
  · subst r4
    exact h.legal.2.2.2.2.1 rfl
  let k5 := r4
  have d05 : k0 ≠ k5 := Ne.symm h0
  have d15 : k1 ≠ k5 := Ne.symm h1
  have d25 : k2 ≠ k5 := Ne.symm h2
  have d35 : k3 ≠ k5 := Ne.symm h3
  have d45 : k4 ≠ k5 := Ne.symm h4
  exact win04245 R d01 d02 d03 d04 d05 d12 d13 d14 d15 d23 d24 d25 d34 d35 d45 h

private theorem split0423 (R : Rules V D) {k0 k1 k2 k3 k4 r4 : Fin D}
    (d01 : k0 ≠ k1) (d02 : k0 ≠ k2) (d03 : k0 ≠ k3) (d04 : k0 ≠ k4) (d12 : k1 ≠ k2) (d13 : k1 ≠ k3) (d14 : k1 ≠ k4) (d23 : k2 ≠ k3) (d24 : k2 ≠ k4) (d34 : k3 ≠ k4)
    (h : Bad V k0 k4 k2 k3 r4 k0 k1 k2 k3) : False := by
  by_cases h0 : r4 = k0
  · subst r4
    exact win04230 R d01 d02 d03 d04 d12 d13 d14 d23 d24 d34 h
  by_cases h1 : r4 = k1
  · subst r4
    exact win04231 R d01 d02 d03 d04 d12 d13 d14 d23 d24 d34 h
  by_cases h2 : r4 = k2
  · subst r4
    exact h.legal.2.2.2.1 rfl
  by_cases h3 : r4 = k3
  · subst r4
    exact h.legal.2.2.2.2.1 rfl
  by_cases h4 : r4 = k4
  · subst r4
    exact win04234 R d01 d02 d03 d04 d12 d13 d14 d23 d24 d34 h
  let k5 := r4
  have d05 : k0 ≠ k5 := Ne.symm h0
  have d15 : k1 ≠ k5 := Ne.symm h1
  have d25 : k2 ≠ k5 := Ne.symm h2
  have d35 : k3 ≠ k5 := Ne.symm h3
  have d45 : k4 ≠ k5 := Ne.symm h4
  exact win04235 R d01 d02 d03 d04 d05 d12 d13 d14 d15 d23 d24 d25 d34 d35 d45 h

private theorem split0415 (R : Rules V D) {k0 k1 k2 k3 k4 k5 r4 : Fin D}
    (d01 : k0 ≠ k1) (d02 : k0 ≠ k2) (d03 : k0 ≠ k3) (d04 : k0 ≠ k4) (d05 : k0 ≠ k5) (d12 : k1 ≠ k2) (d13 : k1 ≠ k3) (d14 : k1 ≠ k4) (d15 : k1 ≠ k5) (d23 : k2 ≠ k3) (d24 : k2 ≠ k4) (d25 : k2 ≠ k5) (d34 : k3 ≠ k4) (d35 : k3 ≠ k5) (d45 : k4 ≠ k5)
    (h : Bad V k0 k4 k1 k5 r4 k0 k1 k2 k3) : False := by
  by_cases h0 : r4 = k0
  · subst r4
    exact win04150 R d01 d02 d03 d04 d05 d12 d13 d14 d15 d23 d24 d25 d34 d35 d45 h
  by_cases h1 : r4 = k1
  · subst r4
    exact h.legal.2.2.2.1 rfl
  by_cases h2 : r4 = k2
  · subst r4
    exact h.legal.2.2.2.2.2.2.2.1 rfl
  by_cases h3 : r4 = k3
  · subst r4
    exact h.legal.2.2.2.2.2.2.2.2 rfl
  by_cases h4 : r4 = k4
  · subst r4
    exact win04154 R d01 d02 d03 d04 d05 d12 d13 d14 d15 d23 d24 d25 d34 d35 d45 h
  by_cases h5 : r4 = k5
  · subst r4
    exact h.legal.2.2.2.2.1 rfl
  let k6 := r4
  have d06 : k0 ≠ k6 := Ne.symm h0
  have d16 : k1 ≠ k6 := Ne.symm h1
  have d26 : k2 ≠ k6 := Ne.symm h2
  have d36 : k3 ≠ k6 := Ne.symm h3
  have d46 : k4 ≠ k6 := Ne.symm h4
  have d56 : k5 ≠ k6 := Ne.symm h5
  exact win04156 R d01 d02 d03 d04 d05 d06 d12 d13 d14 d15 d16 d23 d24 d25 d26 d34 d35 d36 d45 d46 d56 h

private theorem split0414 (R : Rules V D) {k0 k1 k2 k3 k4 r4 : Fin D}
    (d01 : k0 ≠ k1) (d02 : k0 ≠ k2) (d03 : k0 ≠ k3) (d04 : k0 ≠ k4) (d12 : k1 ≠ k2) (d13 : k1 ≠ k3) (d14 : k1 ≠ k4) (d23 : k2 ≠ k3) (d24 : k2 ≠ k4) (d34 : k3 ≠ k4)
    (h : Bad V k0 k4 k1 k4 r4 k0 k1 k2 k3) : False := by
  by_cases h0 : r4 = k0
  · subst r4
    exact win04140 R d01 d02 d03 d04 d12 d13 d14 d23 d24 d34 h
  by_cases h1 : r4 = k1
  · subst r4
    exact h.legal.2.2.2.1 rfl
  by_cases h2 : r4 = k2
  · subst r4
    exact h.legal.2.2.2.2.2.2.2.1 rfl
  by_cases h3 : r4 = k3
  · subst r4
    exact h.legal.2.2.2.2.2.2.2.2 rfl
  by_cases h4 : r4 = k4
  · subst r4
    exact h.legal.2.2.2.2.1 rfl
  let k5 := r4
  have d05 : k0 ≠ k5 := Ne.symm h0
  have d15 : k1 ≠ k5 := Ne.symm h1
  have d25 : k2 ≠ k5 := Ne.symm h2
  have d35 : k3 ≠ k5 := Ne.symm h3
  have d45 : k4 ≠ k5 := Ne.symm h4
  exact win04145 R d01 d02 d03 d04 d05 d12 d13 d14 d15 d23 d24 d25 d34 d35 d45 h

private theorem split0412 (R : Rules V D) {k0 k1 k2 k3 k4 r4 : Fin D}
    (d01 : k0 ≠ k1) (d02 : k0 ≠ k2) (d03 : k0 ≠ k3) (d04 : k0 ≠ k4) (d12 : k1 ≠ k2) (d13 : k1 ≠ k3) (d14 : k1 ≠ k4) (d23 : k2 ≠ k3) (d24 : k2 ≠ k4) (d34 : k3 ≠ k4)
    (h : Bad V k0 k4 k1 k2 r4 k0 k1 k2 k3) : False := by
  by_cases h0 : r4 = k0
  · subst r4
    exact win04120 R d01 d02 d03 d04 d12 d13 d14 d23 d24 d34 h
  by_cases h1 : r4 = k1
  · subst r4
    exact h.legal.2.2.2.1 rfl
  by_cases h2 : r4 = k2
  · subst r4
    exact h.legal.2.2.2.2.1 rfl
  by_cases h3 : r4 = k3
  · subst r4
    exact h.legal.2.2.2.2.2.2.2.2 rfl
  by_cases h4 : r4 = k4
  · subst r4
    exact win04124 R d01 d02 d03 d04 d12 d13 d14 d23 d24 d34 h
  let k5 := r4
  have d05 : k0 ≠ k5 := Ne.symm h0
  have d15 : k1 ≠ k5 := Ne.symm h1
  have d25 : k2 ≠ k5 := Ne.symm h2
  have d35 : k3 ≠ k5 := Ne.symm h3
  have d45 : k4 ≠ k5 := Ne.symm h4
  exact win04125 R d01 d02 d03 d04 d05 d12 d13 d14 d15 d23 d24 d25 d34 d35 d45 h

private theorem split0405 (R : Rules V D) {k0 k1 k2 k3 k4 k5 r4 : Fin D}
    (d01 : k0 ≠ k1) (d02 : k0 ≠ k2) (d03 : k0 ≠ k3) (d04 : k0 ≠ k4) (d05 : k0 ≠ k5) (d12 : k1 ≠ k2) (d13 : k1 ≠ k3) (d14 : k1 ≠ k4) (d15 : k1 ≠ k5) (d23 : k2 ≠ k3) (d24 : k2 ≠ k4) (d25 : k2 ≠ k5) (d34 : k3 ≠ k4) (d35 : k3 ≠ k5) (d45 : k4 ≠ k5)
    (h : Bad V k0 k4 k0 k5 r4 k0 k1 k2 k3) : False := by
  by_cases h0 : r4 = k0
  · subst r4
    exact h.legal.2.2.2.1 rfl
  by_cases h1 : r4 = k1
  · subst r4
    exact win04051 R d01 d02 d03 d04 d05 d12 d13 d14 d15 d23 d24 d25 d34 d35 d45 h
  by_cases h2 : r4 = k2
  · subst r4
    exact h.legal.2.2.2.2.2.2.2.1 rfl
  by_cases h3 : r4 = k3
  · subst r4
    exact h.legal.2.2.2.2.2.2.2.2 rfl
  by_cases h4 : r4 = k4
  · subst r4
    exact win04054 R d01 d02 d03 d04 d05 d12 d13 d14 d15 d23 d24 d25 d34 d35 d45 h
  by_cases h5 : r4 = k5
  · subst r4
    exact h.legal.2.2.2.2.1 rfl
  let k6 := r4
  have d06 : k0 ≠ k6 := Ne.symm h0
  have d16 : k1 ≠ k6 := Ne.symm h1
  have d26 : k2 ≠ k6 := Ne.symm h2
  have d36 : k3 ≠ k6 := Ne.symm h3
  have d46 : k4 ≠ k6 := Ne.symm h4
  have d56 : k5 ≠ k6 := Ne.symm h5
  exact win04056 R d01 d02 d03 d04 d05 d06 d12 d13 d14 d15 d16 d23 d24 d25 d26 d34 d35 d36 d45 d46 d56 h

private theorem split0404 (R : Rules V D) {k0 k1 k2 k3 k4 r4 : Fin D}
    (d01 : k0 ≠ k1) (d02 : k0 ≠ k2) (d03 : k0 ≠ k3) (d04 : k0 ≠ k4) (d12 : k1 ≠ k2) (d13 : k1 ≠ k3) (d14 : k1 ≠ k4) (d23 : k2 ≠ k3) (d24 : k2 ≠ k4) (d34 : k3 ≠ k4)
    (h : Bad V k0 k4 k0 k4 r4 k0 k1 k2 k3) : False := by
  by_cases h0 : r4 = k0
  · subst r4
    exact h.legal.2.2.2.1 rfl
  by_cases h1 : r4 = k1
  · subst r4
    exact win04041 R d01 d02 d03 d04 d12 d13 d14 d23 d24 d34 h
  by_cases h2 : r4 = k2
  · subst r4
    exact h.legal.2.2.2.2.2.2.2.1 rfl
  by_cases h3 : r4 = k3
  · subst r4
    exact h.legal.2.2.2.2.2.2.2.2 rfl
  by_cases h4 : r4 = k4
  · subst r4
    exact h.legal.2.2.2.2.1 rfl
  let k5 := r4
  have d05 : k0 ≠ k5 := Ne.symm h0
  have d15 : k1 ≠ k5 := Ne.symm h1
  have d25 : k2 ≠ k5 := Ne.symm h2
  have d35 : k3 ≠ k5 := Ne.symm h3
  have d45 : k4 ≠ k5 := Ne.symm h4
  exact win04045 R d01 d02 d03 d04 d05 d12 d13 d14 d15 d23 d24 d25 d34 d35 d45 h

private theorem split0402 (R : Rules V D) {k0 k1 k2 k3 k4 r4 : Fin D}
    (d01 : k0 ≠ k1) (d02 : k0 ≠ k2) (d03 : k0 ≠ k3) (d04 : k0 ≠ k4) (d12 : k1 ≠ k2) (d13 : k1 ≠ k3) (d14 : k1 ≠ k4) (d23 : k2 ≠ k3) (d24 : k2 ≠ k4) (d34 : k3 ≠ k4)
    (h : Bad V k0 k4 k0 k2 r4 k0 k1 k2 k3) : False := by
  by_cases h0 : r4 = k0
  · subst r4
    exact h.legal.2.2.2.1 rfl
  by_cases h1 : r4 = k1
  · subst r4
    exact win04021 R d01 d02 d03 d04 d12 d13 d14 d23 d24 d34 h
  by_cases h2 : r4 = k2
  · subst r4
    exact h.legal.2.2.2.2.1 rfl
  by_cases h3 : r4 = k3
  · subst r4
    exact h.legal.2.2.2.2.2.2.2.2 rfl
  by_cases h4 : r4 = k4
  · subst r4
    exact win04024 R d01 d02 d03 d04 d12 d13 d14 d23 d24 d34 h
  let k5 := r4
  have d05 : k0 ≠ k5 := Ne.symm h0
  have d15 : k1 ≠ k5 := Ne.symm h1
  have d25 : k2 ≠ k5 := Ne.symm h2
  have d35 : k3 ≠ k5 := Ne.symm h3
  have d45 : k4 ≠ k5 := Ne.symm h4
  exact win04025 R d01 d02 d03 d04 d05 d12 d13 d14 d15 d23 d24 d25 d34 d35 d45 h

private theorem split0245 (R : Rules V D) {k0 k1 k2 k3 k4 k5 r4 : Fin D}
    (d01 : k0 ≠ k1) (d02 : k0 ≠ k2) (d03 : k0 ≠ k3) (d04 : k0 ≠ k4) (d05 : k0 ≠ k5) (d12 : k1 ≠ k2) (d13 : k1 ≠ k3) (d14 : k1 ≠ k4) (d15 : k1 ≠ k5) (d23 : k2 ≠ k3) (d24 : k2 ≠ k4) (d25 : k2 ≠ k5) (d34 : k3 ≠ k4) (d35 : k3 ≠ k5) (d45 : k4 ≠ k5)
    (h : Bad V k0 k2 k4 k5 r4 k0 k1 k2 k3) : False := by
  by_cases h0 : r4 = k0
  · subst r4
    exact win02450 R d01 d02 d03 d04 d05 d12 d13 d14 d15 d23 d24 d25 d34 d35 d45 h
  by_cases h1 : r4 = k1
  · subst r4
    exact win02451 R d01 d02 d03 d04 d05 d12 d13 d14 d15 d23 d24 d25 d34 d35 d45 h
  by_cases h2 : r4 = k2
  · subst r4
    exact h.legal.2.2.2.2.2.2.2.1 rfl
  by_cases h3 : r4 = k3
  · subst r4
    exact h.legal.2.2.2.2.2.2.2.2 rfl
  by_cases h4 : r4 = k4
  · subst r4
    exact h.legal.2.2.2.1 rfl
  by_cases h5 : r4 = k5
  · subst r4
    exact h.legal.2.2.2.2.1 rfl
  let k6 := r4
  have d06 : k0 ≠ k6 := Ne.symm h0
  have d16 : k1 ≠ k6 := Ne.symm h1
  have d26 : k2 ≠ k6 := Ne.symm h2
  have d36 : k3 ≠ k6 := Ne.symm h3
  have d46 : k4 ≠ k6 := Ne.symm h4
  have d56 : k5 ≠ k6 := Ne.symm h5
  exact win02456 R d01 d02 d03 d04 d05 d06 d12 d13 d14 d15 d16 d23 d24 d25 d26 d34 d35 d36 d45 d46 d56 h

private theorem split0243 (R : Rules V D) {k0 k1 k2 k3 k4 r4 : Fin D}
    (d01 : k0 ≠ k1) (d02 : k0 ≠ k2) (d03 : k0 ≠ k3) (d04 : k0 ≠ k4) (d12 : k1 ≠ k2) (d13 : k1 ≠ k3) (d14 : k1 ≠ k4) (d23 : k2 ≠ k3) (d24 : k2 ≠ k4) (d34 : k3 ≠ k4)
    (h : Bad V k0 k2 k4 k3 r4 k0 k1 k2 k3) : False := by
  by_cases h0 : r4 = k0
  · subst r4
    exact win02430 R d01 d02 d03 d04 d12 d13 d14 d23 d24 d34 h
  by_cases h1 : r4 = k1
  · subst r4
    exact win02431 R d01 d02 d03 d04 d12 d13 d14 d23 d24 d34 h
  by_cases h2 : r4 = k2
  · subst r4
    exact h.legal.2.2.2.2.2.2.2.1 rfl
  by_cases h3 : r4 = k3
  · subst r4
    exact h.legal.2.2.2.2.1 rfl
  by_cases h4 : r4 = k4
  · subst r4
    exact h.legal.2.2.2.1 rfl
  let k5 := r4
  have d05 : k0 ≠ k5 := Ne.symm h0
  have d15 : k1 ≠ k5 := Ne.symm h1
  have d25 : k2 ≠ k5 := Ne.symm h2
  have d35 : k3 ≠ k5 := Ne.symm h3
  have d45 : k4 ≠ k5 := Ne.symm h4
  exact win02435 R d01 d02 d03 d04 d05 d12 d13 d14 d15 d23 d24 d25 d34 d35 d45 h

private theorem split0242 (R : Rules V D) {k0 k1 k2 k3 k4 r4 : Fin D}
    (d01 : k0 ≠ k1) (d02 : k0 ≠ k2) (d03 : k0 ≠ k3) (d04 : k0 ≠ k4) (d12 : k1 ≠ k2) (d13 : k1 ≠ k3) (d14 : k1 ≠ k4) (d23 : k2 ≠ k3) (d24 : k2 ≠ k4) (d34 : k3 ≠ k4)
    (h : Bad V k0 k2 k4 k2 r4 k0 k1 k2 k3) : False := by
  by_cases h0 : r4 = k0
  · subst r4
    exact win02420 R d01 d02 d03 d04 d12 d13 d14 d23 d24 d34 h
  by_cases h1 : r4 = k1
  · subst r4
    exact win02421 R d01 d02 d03 d04 d12 d13 d14 d23 d24 d34 h
  by_cases h2 : r4 = k2
  · subst r4
    exact h.legal.2.2.2.2.1 rfl
  by_cases h3 : r4 = k3
  · subst r4
    exact h.legal.2.2.2.2.2.2.2.2 rfl
  by_cases h4 : r4 = k4
  · subst r4
    exact h.legal.2.2.2.1 rfl
  let k5 := r4
  have d05 : k0 ≠ k5 := Ne.symm h0
  have d15 : k1 ≠ k5 := Ne.symm h1
  have d25 : k2 ≠ k5 := Ne.symm h2
  have d35 : k3 ≠ k5 := Ne.symm h3
  have d45 : k4 ≠ k5 := Ne.symm h4
  exact win02425 R d01 d02 d03 d04 d05 d12 d13 d14 d15 d23 d24 d25 d34 d35 d45 h

private theorem split0234 (R : Rules V D) {k0 k1 k2 k3 k4 r4 : Fin D}
    (d01 : k0 ≠ k1) (d02 : k0 ≠ k2) (d03 : k0 ≠ k3) (d04 : k0 ≠ k4) (d12 : k1 ≠ k2) (d13 : k1 ≠ k3) (d14 : k1 ≠ k4) (d23 : k2 ≠ k3) (d24 : k2 ≠ k4) (d34 : k3 ≠ k4)
    (h : Bad V k0 k2 k3 k4 r4 k0 k1 k2 k3) : False := by
  by_cases h0 : r4 = k0
  · subst r4
    exact win02340 R d01 d02 d03 d04 d12 d13 d14 d23 d24 d34 h
  by_cases h1 : r4 = k1
  · subst r4
    exact win02341 R d01 d02 d03 d04 d12 d13 d14 d23 d24 d34 h
  by_cases h2 : r4 = k2
  · subst r4
    exact h.legal.2.2.2.2.2.2.2.1 rfl
  by_cases h3 : r4 = k3
  · subst r4
    exact h.legal.2.2.2.1 rfl
  by_cases h4 : r4 = k4
  · subst r4
    exact h.legal.2.2.2.2.1 rfl
  let k5 := r4
  have d05 : k0 ≠ k5 := Ne.symm h0
  have d15 : k1 ≠ k5 := Ne.symm h1
  have d25 : k2 ≠ k5 := Ne.symm h2
  have d35 : k3 ≠ k5 := Ne.symm h3
  have d45 : k4 ≠ k5 := Ne.symm h4
  exact win02345 R d01 d02 d03 d04 d05 d12 d13 d14 d15 d23 d24 d25 d34 d35 d45 h

private theorem split0232 (R : Rules V D) {k0 k1 k2 k3 r4 : Fin D}
    (d01 : k0 ≠ k1) (d02 : k0 ≠ k2) (d03 : k0 ≠ k3) (d12 : k1 ≠ k2) (d13 : k1 ≠ k3) (d23 : k2 ≠ k3)
    (h : Bad V k0 k2 k3 k2 r4 k0 k1 k2 k3) : False := by
  by_cases h0 : r4 = k0
  · subst r4
    exact win02320 R d01 d02 d03 d12 d13 d23 h
  by_cases h1 : r4 = k1
  · subst r4
    exact win02321 R d01 d02 d03 d12 d13 d23 h
  by_cases h2 : r4 = k2
  · subst r4
    exact h.legal.2.2.2.2.1 rfl
  by_cases h3 : r4 = k3
  · subst r4
    exact h.legal.2.2.2.1 rfl
  let k4 := r4
  have d04 : k0 ≠ k4 := Ne.symm h0
  have d14 : k1 ≠ k4 := Ne.symm h1
  have d24 : k2 ≠ k4 := Ne.symm h2
  have d34 : k3 ≠ k4 := Ne.symm h3
  exact win02324 R d01 d02 d03 d04 d12 d13 d14 d23 d24 d34 h

private theorem split0214 (R : Rules V D) {k0 k1 k2 k3 k4 r4 : Fin D}
    (d01 : k0 ≠ k1) (d02 : k0 ≠ k2) (d03 : k0 ≠ k3) (d04 : k0 ≠ k4) (d12 : k1 ≠ k2) (d13 : k1 ≠ k3) (d14 : k1 ≠ k4) (d23 : k2 ≠ k3) (d24 : k2 ≠ k4) (d34 : k3 ≠ k4)
    (h : Bad V k0 k2 k1 k4 r4 k0 k1 k2 k3) : False := by
  by_cases h0 : r4 = k0
  · subst r4
    exact win02140 R d01 d02 d03 d04 d12 d13 d14 d23 d24 d34 h
  by_cases h1 : r4 = k1
  · subst r4
    exact h.legal.2.2.2.1 rfl
  by_cases h2 : r4 = k2
  · subst r4
    exact h.legal.2.2.2.2.2.2.2.1 rfl
  by_cases h3 : r4 = k3
  · subst r4
    exact h.legal.2.2.2.2.2.2.2.2 rfl
  by_cases h4 : r4 = k4
  · subst r4
    exact h.legal.2.2.2.2.1 rfl
  let k5 := r4
  have d05 : k0 ≠ k5 := Ne.symm h0
  have d15 : k1 ≠ k5 := Ne.symm h1
  have d25 : k2 ≠ k5 := Ne.symm h2
  have d35 : k3 ≠ k5 := Ne.symm h3
  have d45 : k4 ≠ k5 := Ne.symm h4
  exact win02145 R d01 d02 d03 d04 d05 d12 d13 d14 d15 d23 d24 d25 d34 d35 d45 h

private theorem split0213 (R : Rules V D) {k0 k1 k2 k3 r4 : Fin D}
    (d01 : k0 ≠ k1) (d02 : k0 ≠ k2) (d03 : k0 ≠ k3) (d12 : k1 ≠ k2) (d13 : k1 ≠ k3) (d23 : k2 ≠ k3)
    (h : Bad V k0 k2 k1 k3 r4 k0 k1 k2 k3) : False := by
  by_cases h0 : r4 = k0
  · subst r4
    exact win02130 R d01 d02 d03 d12 d13 d23 h
  by_cases h1 : r4 = k1
  · subst r4
    exact h.legal.2.2.2.1 rfl
  by_cases h2 : r4 = k2
  · subst r4
    exact h.legal.2.2.2.2.2.2.2.1 rfl
  by_cases h3 : r4 = k3
  · subst r4
    exact h.legal.2.2.2.2.1 rfl
  let k4 := r4
  have d04 : k0 ≠ k4 := Ne.symm h0
  have d14 : k1 ≠ k4 := Ne.symm h1
  have d24 : k2 ≠ k4 := Ne.symm h2
  have d34 : k3 ≠ k4 := Ne.symm h3
  exact win02134 R d01 d02 d03 d04 d12 d13 d14 d23 d24 d34 h

private theorem split0212 (R : Rules V D) {k0 k1 k2 k3 r4 : Fin D}
    (d01 : k0 ≠ k1) (d02 : k0 ≠ k2) (d03 : k0 ≠ k3) (d12 : k1 ≠ k2) (d13 : k1 ≠ k3) (d23 : k2 ≠ k3)
    (h : Bad V k0 k2 k1 k2 r4 k0 k1 k2 k3) : False := by
  by_cases h0 : r4 = k0
  · subst r4
    exact win02120 R d01 d02 d03 d12 d13 d23 h
  by_cases h1 : r4 = k1
  · subst r4
    exact h.legal.2.2.2.1 rfl
  by_cases h2 : r4 = k2
  · subst r4
    exact h.legal.2.2.2.2.1 rfl
  by_cases h3 : r4 = k3
  · subst r4
    exact h.legal.2.2.2.2.2.2.2.2 rfl
  let k4 := r4
  have d04 : k0 ≠ k4 := Ne.symm h0
  have d14 : k1 ≠ k4 := Ne.symm h1
  have d24 : k2 ≠ k4 := Ne.symm h2
  have d34 : k3 ≠ k4 := Ne.symm h3
  exact win02124 R d01 d02 d03 d04 d12 d13 d14 d23 d24 d34 h

private theorem split0204 (R : Rules V D) {k0 k1 k2 k3 k4 r4 : Fin D}
    (d01 : k0 ≠ k1) (d02 : k0 ≠ k2) (d03 : k0 ≠ k3) (d04 : k0 ≠ k4) (d12 : k1 ≠ k2) (d13 : k1 ≠ k3) (d14 : k1 ≠ k4) (d23 : k2 ≠ k3) (d24 : k2 ≠ k4) (d34 : k3 ≠ k4)
    (h : Bad V k0 k2 k0 k4 r4 k0 k1 k2 k3) : False := by
  by_cases h0 : r4 = k0
  · subst r4
    exact h.legal.2.2.2.1 rfl
  by_cases h1 : r4 = k1
  · subst r4
    exact win02041 R d01 d02 d03 d04 d12 d13 d14 d23 d24 d34 h
  by_cases h2 : r4 = k2
  · subst r4
    exact h.legal.2.2.2.2.2.2.2.1 rfl
  by_cases h3 : r4 = k3
  · subst r4
    exact h.legal.2.2.2.2.2.2.2.2 rfl
  by_cases h4 : r4 = k4
  · subst r4
    exact h.legal.2.2.2.2.1 rfl
  let k5 := r4
  have d05 : k0 ≠ k5 := Ne.symm h0
  have d15 : k1 ≠ k5 := Ne.symm h1
  have d25 : k2 ≠ k5 := Ne.symm h2
  have d35 : k3 ≠ k5 := Ne.symm h3
  have d45 : k4 ≠ k5 := Ne.symm h4
  exact win02045 R d01 d02 d03 d04 d05 d12 d13 d14 d15 d23 d24 d25 d34 d35 d45 h

private theorem split0203 (R : Rules V D) {k0 k1 k2 k3 r4 : Fin D}
    (d01 : k0 ≠ k1) (d02 : k0 ≠ k2) (d03 : k0 ≠ k3) (d12 : k1 ≠ k2) (d13 : k1 ≠ k3) (d23 : k2 ≠ k3)
    (h : Bad V k0 k2 k0 k3 r4 k0 k1 k2 k3) : False := by
  by_cases h0 : r4 = k0
  · subst r4
    exact h.legal.2.2.2.1 rfl
  by_cases h1 : r4 = k1
  · subst r4
    exact win02031 R d01 d02 d03 d12 d13 d23 h
  by_cases h2 : r4 = k2
  · subst r4
    exact h.legal.2.2.2.2.2.2.2.1 rfl
  by_cases h3 : r4 = k3
  · subst r4
    exact h.legal.2.2.2.2.1 rfl
  let k4 := r4
  have d04 : k0 ≠ k4 := Ne.symm h0
  have d14 : k1 ≠ k4 := Ne.symm h1
  have d24 : k2 ≠ k4 := Ne.symm h2
  have d34 : k3 ≠ k4 := Ne.symm h3
  exact win02034 R d01 d02 d03 d04 d12 d13 d14 d23 d24 d34 h

private theorem split0202 (R : Rules V D) {k0 k1 k2 k3 r4 : Fin D}
    (d01 : k0 ≠ k1) (d02 : k0 ≠ k2) (d03 : k0 ≠ k3) (d12 : k1 ≠ k2) (d13 : k1 ≠ k3) (d23 : k2 ≠ k3)
    (h : Bad V k0 k2 k0 k2 r4 k0 k1 k2 k3) : False := by
  by_cases h0 : r4 = k0
  · subst r4
    exact h.legal.2.2.2.1 rfl
  by_cases h1 : r4 = k1
  · subst r4
    exact win02021 R d01 d02 d03 d12 d13 d23 h
  by_cases h2 : r4 = k2
  · subst r4
    exact h.legal.2.2.2.2.1 rfl
  by_cases h3 : r4 = k3
  · subst r4
    exact h.legal.2.2.2.2.2.2.2.2 rfl
  let k4 := r4
  have d04 : k0 ≠ k4 := Ne.symm h0
  have d14 : k1 ≠ k4 := Ne.symm h1
  have d24 : k2 ≠ k4 := Ne.symm h2
  have d34 : k3 ≠ k4 := Ne.symm h3
  exact win02024 R d01 d02 d03 d04 d12 d13 d14 d23 d24 d34 h

private theorem split0145 (R : Rules V D) {k0 k1 k2 k3 k4 k5 r4 : Fin D}
    (d01 : k0 ≠ k1) (d02 : k0 ≠ k2) (d03 : k0 ≠ k3) (d04 : k0 ≠ k4) (d05 : k0 ≠ k5) (d12 : k1 ≠ k2) (d13 : k1 ≠ k3) (d14 : k1 ≠ k4) (d15 : k1 ≠ k5) (d23 : k2 ≠ k3) (d24 : k2 ≠ k4) (d25 : k2 ≠ k5) (d34 : k3 ≠ k4) (d35 : k3 ≠ k5) (d45 : k4 ≠ k5)
    (h : Bad V k0 k1 k4 k5 r4 k0 k1 k2 k3) : False := by
  by_cases h0 : r4 = k0
  · subst r4
    exact win01450 R d01 d02 d03 d04 d05 d12 d13 d14 d15 d23 d24 d25 d34 d35 d45 h
  by_cases h1 : r4 = k1
  · subst r4
    exact win01451 R d01 d02 d03 d04 d05 d12 d13 d14 d15 d23 d24 d25 d34 d35 d45 h
  by_cases h2 : r4 = k2
  · subst r4
    exact h.legal.2.2.2.2.2.2.2.1 rfl
  by_cases h3 : r4 = k3
  · subst r4
    exact h.legal.2.2.2.2.2.2.2.2 rfl
  by_cases h4 : r4 = k4
  · subst r4
    exact h.legal.2.2.2.1 rfl
  by_cases h5 : r4 = k5
  · subst r4
    exact h.legal.2.2.2.2.1 rfl
  let k6 := r4
  have d06 : k0 ≠ k6 := Ne.symm h0
  have d16 : k1 ≠ k6 := Ne.symm h1
  have d26 : k2 ≠ k6 := Ne.symm h2
  have d36 : k3 ≠ k6 := Ne.symm h3
  have d46 : k4 ≠ k6 := Ne.symm h4
  have d56 : k5 ≠ k6 := Ne.symm h5
  exact win01456 R d01 d02 d03 d04 d05 d06 d12 d13 d14 d15 d16 d23 d24 d25 d26 d34 d35 d36 d45 d46 d56 h

private theorem split0142 (R : Rules V D) {k0 k1 k2 k3 k4 r4 : Fin D}
    (d01 : k0 ≠ k1) (d02 : k0 ≠ k2) (d03 : k0 ≠ k3) (d04 : k0 ≠ k4) (d12 : k1 ≠ k2) (d13 : k1 ≠ k3) (d14 : k1 ≠ k4) (d23 : k2 ≠ k3) (d24 : k2 ≠ k4) (d34 : k3 ≠ k4)
    (h : Bad V k0 k1 k4 k2 r4 k0 k1 k2 k3) : False := by
  by_cases h0 : r4 = k0
  · subst r4
    exact win01420 R d01 d02 d03 d04 d12 d13 d14 d23 d24 d34 h
  by_cases h1 : r4 = k1
  · subst r4
    exact win01421 R d01 d02 d03 d04 d12 d13 d14 d23 d24 d34 h
  by_cases h2 : r4 = k2
  · subst r4
    exact h.legal.2.2.2.2.1 rfl
  by_cases h3 : r4 = k3
  · subst r4
    exact h.legal.2.2.2.2.2.2.2.2 rfl
  by_cases h4 : r4 = k4
  · subst r4
    exact h.legal.2.2.2.1 rfl
  let k5 := r4
  have d05 : k0 ≠ k5 := Ne.symm h0
  have d15 : k1 ≠ k5 := Ne.symm h1
  have d25 : k2 ≠ k5 := Ne.symm h2
  have d35 : k3 ≠ k5 := Ne.symm h3
  have d45 : k4 ≠ k5 := Ne.symm h4
  exact win01425 R d01 d02 d03 d04 d05 d12 d13 d14 d15 d23 d24 d25 d34 d35 d45 h

private theorem split0124 (R : Rules V D) {k0 k1 k2 k3 k4 r4 : Fin D}
    (d01 : k0 ≠ k1) (d02 : k0 ≠ k2) (d03 : k0 ≠ k3) (d04 : k0 ≠ k4) (d12 : k1 ≠ k2) (d13 : k1 ≠ k3) (d14 : k1 ≠ k4) (d23 : k2 ≠ k3) (d24 : k2 ≠ k4) (d34 : k3 ≠ k4)
    (h : Bad V k0 k1 k2 k4 r4 k0 k1 k2 k3) : False := by
  by_cases h0 : r4 = k0
  · subst r4
    exact win01240 R d01 d02 d03 d04 d12 d13 d14 d23 d24 d34 h
  by_cases h1 : r4 = k1
  · subst r4
    exact win01241 R d01 d02 d03 d04 d12 d13 d14 d23 d24 d34 h
  by_cases h2 : r4 = k2
  · subst r4
    exact h.legal.2.2.2.1 rfl
  by_cases h3 : r4 = k3
  · subst r4
    exact h.legal.2.2.2.2.2.2.2.2 rfl
  by_cases h4 : r4 = k4
  · subst r4
    exact h.legal.2.2.2.2.1 rfl
  let k5 := r4
  have d05 : k0 ≠ k5 := Ne.symm h0
  have d15 : k1 ≠ k5 := Ne.symm h1
  have d25 : k2 ≠ k5 := Ne.symm h2
  have d35 : k3 ≠ k5 := Ne.symm h3
  have d45 : k4 ≠ k5 := Ne.symm h4
  exact win01245 R d01 d02 d03 d04 d05 d12 d13 d14 d15 d23 d24 d25 d34 d35 d45 h

private theorem split0123 (R : Rules V D) {k0 k1 k2 k3 r4 : Fin D}
    (d01 : k0 ≠ k1) (d02 : k0 ≠ k2) (d03 : k0 ≠ k3) (d12 : k1 ≠ k2) (d13 : k1 ≠ k3) (d23 : k2 ≠ k3)
    (h : Bad V k0 k1 k2 k3 r4 k0 k1 k2 k3) : False := by
  by_cases h0 : r4 = k0
  · subst r4
    exact win01230 R d01 d02 d03 d12 d13 d23 h
  by_cases h1 : r4 = k1
  · subst r4
    exact win01231 R d01 d02 d03 d12 d13 d23 h
  by_cases h2 : r4 = k2
  · subst r4
    exact h.legal.2.2.2.1 rfl
  by_cases h3 : r4 = k3
  · subst r4
    exact h.legal.2.2.2.2.1 rfl
  let k4 := r4
  have d04 : k0 ≠ k4 := Ne.symm h0
  have d14 : k1 ≠ k4 := Ne.symm h1
  have d24 : k2 ≠ k4 := Ne.symm h2
  have d34 : k3 ≠ k4 := Ne.symm h3
  exact win01234 R d01 d02 d03 d04 d12 d13 d14 d23 d24 d34 h

private theorem split0104 (R : Rules V D) {k0 k1 k2 k3 k4 r4 : Fin D}
    (d01 : k0 ≠ k1) (d02 : k0 ≠ k2) (d03 : k0 ≠ k3) (d04 : k0 ≠ k4) (d12 : k1 ≠ k2) (d13 : k1 ≠ k3) (d14 : k1 ≠ k4) (d23 : k2 ≠ k3) (d24 : k2 ≠ k4) (d34 : k3 ≠ k4)
    (h : Bad V k0 k1 k0 k4 r4 k0 k1 k2 k3) : False := by
  by_cases h0 : r4 = k0
  · subst r4
    exact h.legal.2.2.2.1 rfl
  by_cases h1 : r4 = k1
  · subst r4
    exact win01041 R d01 d02 d03 d04 d12 d13 d14 d23 d24 d34 h
  by_cases h2 : r4 = k2
  · subst r4
    exact h.legal.2.2.2.2.2.2.2.1 rfl
  by_cases h3 : r4 = k3
  · subst r4
    exact h.legal.2.2.2.2.2.2.2.2 rfl
  by_cases h4 : r4 = k4
  · subst r4
    exact h.legal.2.2.2.2.1 rfl
  let k5 := r4
  have d05 : k0 ≠ k5 := Ne.symm h0
  have d15 : k1 ≠ k5 := Ne.symm h1
  have d25 : k2 ≠ k5 := Ne.symm h2
  have d35 : k3 ≠ k5 := Ne.symm h3
  have d45 : k4 ≠ k5 := Ne.symm h4
  exact win01045 R d01 d02 d03 d04 d05 d12 d13 d14 d15 d23 d24 d25 d34 d35 d45 h

private theorem split0102 (R : Rules V D) {k0 k1 k2 k3 r4 : Fin D}
    (d01 : k0 ≠ k1) (d02 : k0 ≠ k2) (d03 : k0 ≠ k3) (d12 : k1 ≠ k2) (d13 : k1 ≠ k3) (d23 : k2 ≠ k3)
    (h : Bad V k0 k1 k0 k2 r4 k0 k1 k2 k3) : False := by
  by_cases h0 : r4 = k0
  · subst r4
    exact h.legal.2.2.2.1 rfl
  by_cases h1 : r4 = k1
  · subst r4
    exact win01021 R d01 d02 d03 d12 d13 d23 h
  by_cases h2 : r4 = k2
  · subst r4
    exact h.legal.2.2.2.2.1 rfl
  by_cases h3 : r4 = k3
  · subst r4
    exact h.legal.2.2.2.2.2.2.2.2 rfl
  let k4 := r4
  have d04 : k0 ≠ k4 := Ne.symm h0
  have d14 : k1 ≠ k4 := Ne.symm h1
  have d24 : k2 ≠ k4 := Ne.symm h2
  have d34 : k3 ≠ k4 := Ne.symm h3
  exact win01024 R d01 d02 d03 d04 d12 d13 d14 d23 d24 d34 h

private theorem split456 (R : Rules V D) {k0 k1 k2 k3 k4 k5 k6 r3 r4 : Fin D}
    (d01 : k0 ≠ k1) (d02 : k0 ≠ k2) (d03 : k0 ≠ k3) (d04 : k0 ≠ k4) (d05 : k0 ≠ k5) (d06 : k0 ≠ k6) (d12 : k1 ≠ k2) (d13 : k1 ≠ k3) (d14 : k1 ≠ k4) (d15 : k1 ≠ k5) (d16 : k1 ≠ k6) (d23 : k2 ≠ k3) (d24 : k2 ≠ k4) (d25 : k2 ≠ k5) (d26 : k2 ≠ k6) (d34 : k3 ≠ k4) (d35 : k3 ≠ k5) (d36 : k3 ≠ k6) (d45 : k4 ≠ k5) (d46 : k4 ≠ k6) (d56 : k5 ≠ k6)
    (h : Bad V k4 k5 k6 r3 r4 k0 k1 k2 k3) : False := by
  by_cases h0 : r3 = k0
  · subst r3
    exact h.legal.2.2.2.2.2.1 rfl
  by_cases h1 : r3 = k1
  · subst r3
    exact h.legal.2.2.2.2.2.2.1 rfl
  by_cases h2 : r3 = k2
  · subst r3
    exact split4562 R d01 d02 d03 d04 d05 d06 d12 d13 d14 d15 d16 d23 d24 d25 d26 d34 d35 d36 d45 d46 d56 h
  by_cases h3 : r3 = k3
  · subst r3
    exact split4562 R d01 d03 d02 d04 d05 d06 d13 d12 d14 d15 d16 d23.symm d34 d35 d36 d24 d25 d26 d45 d46 d56 h.flipU
  by_cases h4 : r3 = k4
  · subst r3
    exact split4564 R d01 d02 d03 d04 d05 d06 d12 d13 d14 d15 d16 d23 d24 d25 d26 d34 d35 d36 d45 d46 d56 h
  by_cases h5 : r3 = k5
  · subst r3
    exact split4565 R d01 d02 d03 d04 d05 d06 d12 d13 d14 d15 d16 d23 d24 d25 d26 d34 d35 d36 d45 d46 d56 h
  by_cases h6 : r3 = k6
  · subst r3
    exact h.legal.2.2.1 rfl
  let k7 := r3
  have d07 : k0 ≠ k7 := Ne.symm h0
  have d17 : k1 ≠ k7 := Ne.symm h1
  have d27 : k2 ≠ k7 := Ne.symm h2
  have d37 : k3 ≠ k7 := Ne.symm h3
  have d47 : k4 ≠ k7 := Ne.symm h4
  have d57 : k5 ≠ k7 := Ne.symm h5
  have d67 : k6 ≠ k7 := Ne.symm h6
  exact split4567 R d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 h

private theorem split454 (R : Rules V D) {k0 k1 k2 k3 k4 k5 r3 r4 : Fin D}
    (d01 : k0 ≠ k1) (d02 : k0 ≠ k2) (d03 : k0 ≠ k3) (d04 : k0 ≠ k4) (d05 : k0 ≠ k5) (d12 : k1 ≠ k2) (d13 : k1 ≠ k3) (d14 : k1 ≠ k4) (d15 : k1 ≠ k5) (d23 : k2 ≠ k3) (d24 : k2 ≠ k4) (d25 : k2 ≠ k5) (d34 : k3 ≠ k4) (d35 : k3 ≠ k5) (d45 : k4 ≠ k5)
    (h : Bad V k4 k5 k4 r3 r4 k0 k1 k2 k3) : False := by
  by_cases h0 : r3 = k0
  · subst r3
    exact h.legal.2.2.2.2.2.1 rfl
  by_cases h1 : r3 = k1
  · subst r3
    exact h.legal.2.2.2.2.2.2.1 rfl
  by_cases h2 : r3 = k2
  · subst r3
    exact split4542 R d01 d02 d03 d04 d05 d12 d13 d14 d15 d23 d24 d25 d34 d35 d45 h
  by_cases h3 : r3 = k3
  · subst r3
    exact split4542 R d01 d03 d02 d04 d05 d13 d12 d14 d15 d23.symm d34 d35 d24 d25 d45 h.flipU
  by_cases h4 : r3 = k4
  · subst r3
    exact h.legal.2.2.1 rfl
  by_cases h5 : r3 = k5
  · subst r3
    exact split4545 R d01 d02 d03 d04 d05 d12 d13 d14 d15 d23 d24 d25 d34 d35 d45 h
  let k6 := r3
  have d06 : k0 ≠ k6 := Ne.symm h0
  have d16 : k1 ≠ k6 := Ne.symm h1
  have d26 : k2 ≠ k6 := Ne.symm h2
  have d36 : k3 ≠ k6 := Ne.symm h3
  have d46 : k4 ≠ k6 := Ne.symm h4
  have d56 : k5 ≠ k6 := Ne.symm h5
  exact split4546 R d01 d02 d03 d04 d05 d06 d12 d13 d14 d15 d16 d23 d24 d25 d26 d34 d35 d36 d45 d46 d56 h

private theorem split450 (R : Rules V D) {k0 k1 k2 k3 k4 k5 r3 r4 : Fin D}
    (d01 : k0 ≠ k1) (d02 : k0 ≠ k2) (d03 : k0 ≠ k3) (d04 : k0 ≠ k4) (d05 : k0 ≠ k5) (d12 : k1 ≠ k2) (d13 : k1 ≠ k3) (d14 : k1 ≠ k4) (d15 : k1 ≠ k5) (d23 : k2 ≠ k3) (d24 : k2 ≠ k4) (d25 : k2 ≠ k5) (d34 : k3 ≠ k4) (d35 : k3 ≠ k5) (d45 : k4 ≠ k5)
    (h : Bad V k4 k5 k0 r3 r4 k0 k1 k2 k3) : False := by
  by_cases h0 : r3 = k0
  · subst r3
    exact h.legal.2.2.1 rfl
  by_cases h1 : r3 = k1
  · subst r3
    exact h.legal.2.2.2.2.2.2.1 rfl
  by_cases h2 : r3 = k2
  · subst r3
    exact split4502 R d01 d02 d03 d04 d05 d12 d13 d14 d15 d23 d24 d25 d34 d35 d45 h
  by_cases h3 : r3 = k3
  · subst r3
    exact split4502 R d01 d03 d02 d04 d05 d13 d12 d14 d15 d23.symm d34 d35 d24 d25 d45 h.flipU
  by_cases h4 : r3 = k4
  · subst r3
    exact split4504 R d01 d02 d03 d04 d05 d12 d13 d14 d15 d23 d24 d25 d34 d35 d45 h
  by_cases h5 : r3 = k5
  · subst r3
    exact split4505 R d01 d02 d03 d04 d05 d12 d13 d14 d15 d23 d24 d25 d34 d35 d45 h
  let k6 := r3
  have d06 : k0 ≠ k6 := Ne.symm h0
  have d16 : k1 ≠ k6 := Ne.symm h1
  have d26 : k2 ≠ k6 := Ne.symm h2
  have d36 : k3 ≠ k6 := Ne.symm h3
  have d46 : k4 ≠ k6 := Ne.symm h4
  have d56 : k5 ≠ k6 := Ne.symm h5
  exact split4506 R d01 d02 d03 d04 d05 d06 d12 d13 d14 d15 d16 d23 d24 d25 d26 d34 d35 d36 d45 d46 d56 h

private theorem split405 (R : Rules V D) {k0 k1 k2 k3 k4 k5 r3 r4 : Fin D}
    (d01 : k0 ≠ k1) (d02 : k0 ≠ k2) (d03 : k0 ≠ k3) (d04 : k0 ≠ k4) (d05 : k0 ≠ k5) (d12 : k1 ≠ k2) (d13 : k1 ≠ k3) (d14 : k1 ≠ k4) (d15 : k1 ≠ k5) (d23 : k2 ≠ k3) (d24 : k2 ≠ k4) (d25 : k2 ≠ k5) (d34 : k3 ≠ k4) (d35 : k3 ≠ k5) (d45 : k4 ≠ k5)
    (h : Bad V k4 k0 k5 r3 r4 k0 k1 k2 k3) : False := by
  by_cases h0 : r3 = k0
  · subst r3
    exact h.legal.2.2.2.2.2.1 rfl
  by_cases h1 : r3 = k1
  · subst r3
    exact h.legal.2.2.2.2.2.2.1 rfl
  by_cases h2 : r3 = k2
  · subst r3
    exact split4052 R d01 d02 d03 d04 d05 d12 d13 d14 d15 d23 d24 d25 d34 d35 d45 h
  by_cases h3 : r3 = k3
  · subst r3
    exact split4052 R d01 d03 d02 d04 d05 d13 d12 d14 d15 d23.symm d34 d35 d24 d25 d45 h.flipU
  by_cases h4 : r3 = k4
  · subst r3
    exact split4054 R d01 d02 d03 d04 d05 d12 d13 d14 d15 d23 d24 d25 d34 d35 d45 h
  by_cases h5 : r3 = k5
  · subst r3
    exact h.legal.2.2.1 rfl
  let k6 := r3
  have d06 : k0 ≠ k6 := Ne.symm h0
  have d16 : k1 ≠ k6 := Ne.symm h1
  have d26 : k2 ≠ k6 := Ne.symm h2
  have d36 : k3 ≠ k6 := Ne.symm h3
  have d46 : k4 ≠ k6 := Ne.symm h4
  have d56 : k5 ≠ k6 := Ne.symm h5
  exact split4056 R d01 d02 d03 d04 d05 d06 d12 d13 d14 d15 d16 d23 d24 d25 d26 d34 d35 d36 d45 d46 d56 h

private theorem split404 (R : Rules V D) {k0 k1 k2 k3 k4 r3 r4 : Fin D}
    (d01 : k0 ≠ k1) (d02 : k0 ≠ k2) (d03 : k0 ≠ k3) (d04 : k0 ≠ k4) (d12 : k1 ≠ k2) (d13 : k1 ≠ k3) (d14 : k1 ≠ k4) (d23 : k2 ≠ k3) (d24 : k2 ≠ k4) (d34 : k3 ≠ k4)
    (h : Bad V k4 k0 k4 r3 r4 k0 k1 k2 k3) : False := by
  by_cases h0 : r3 = k0
  · subst r3
    exact h.legal.2.2.2.2.2.1 rfl
  by_cases h1 : r3 = k1
  · subst r3
    exact h.legal.2.2.2.2.2.2.1 rfl
  by_cases h2 : r3 = k2
  · subst r3
    exact split4042 R d01 d02 d03 d04 d12 d13 d14 d23 d24 d34 h
  by_cases h3 : r3 = k3
  · subst r3
    exact split4042 R d01 d03 d02 d04 d13 d12 d14 d23.symm d34 d24 h.flipU
  by_cases h4 : r3 = k4
  · subst r3
    exact h.legal.2.2.1 rfl
  let k5 := r3
  have d05 : k0 ≠ k5 := Ne.symm h0
  have d15 : k1 ≠ k5 := Ne.symm h1
  have d25 : k2 ≠ k5 := Ne.symm h2
  have d35 : k3 ≠ k5 := Ne.symm h3
  have d45 : k4 ≠ k5 := Ne.symm h4
  exact split4045 R d01 d02 d03 d04 d05 d12 d13 d14 d15 d23 d24 d25 d34 d35 d45 h

private theorem split402 (R : Rules V D) {k0 k1 k2 k3 k4 r3 r4 : Fin D}
    (d01 : k0 ≠ k1) (d02 : k0 ≠ k2) (d03 : k0 ≠ k3) (d04 : k0 ≠ k4) (d12 : k1 ≠ k2) (d13 : k1 ≠ k3) (d14 : k1 ≠ k4) (d23 : k2 ≠ k3) (d24 : k2 ≠ k4) (d34 : k3 ≠ k4)
    (h : Bad V k4 k0 k2 r3 r4 k0 k1 k2 k3) : False := by
  by_cases h0 : r3 = k0
  · subst r3
    exact h.legal.2.2.2.2.2.1 rfl
  by_cases h1 : r3 = k1
  · subst r3
    exact h.legal.2.2.2.2.2.2.1 rfl
  by_cases h2 : r3 = k2
  · subst r3
    exact h.legal.2.2.1 rfl
  by_cases h3 : r3 = k3
  · subst r3
    exact split4023 R d01 d02 d03 d04 d12 d13 d14 d23 d24 d34 h
  by_cases h4 : r3 = k4
  · subst r3
    exact split4024 R d01 d02 d03 d04 d12 d13 d14 d23 d24 d34 h
  let k5 := r3
  have d05 : k0 ≠ k5 := Ne.symm h0
  have d15 : k1 ≠ k5 := Ne.symm h1
  have d25 : k2 ≠ k5 := Ne.symm h2
  have d35 : k3 ≠ k5 := Ne.symm h3
  have d45 : k4 ≠ k5 := Ne.symm h4
  exact split4025 R d01 d02 d03 d04 d05 d12 d13 d14 d15 d23 d24 d25 d34 d35 d45 h

private theorem split401 (R : Rules V D) {k0 k1 k2 k3 k4 r3 r4 : Fin D}
    (d01 : k0 ≠ k1) (d02 : k0 ≠ k2) (d03 : k0 ≠ k3) (d04 : k0 ≠ k4) (d12 : k1 ≠ k2) (d13 : k1 ≠ k3) (d14 : k1 ≠ k4) (d23 : k2 ≠ k3) (d24 : k2 ≠ k4) (d34 : k3 ≠ k4)
    (h : Bad V k4 k0 k1 r3 r4 k0 k1 k2 k3) : False := by
  by_cases h0 : r3 = k0
  · subst r3
    exact h.legal.2.2.2.2.2.1 rfl
  by_cases h1 : r3 = k1
  · subst r3
    exact h.legal.2.2.1 rfl
  by_cases h2 : r3 = k2
  · subst r3
    exact split4012 R d01 d02 d03 d04 d12 d13 d14 d23 d24 d34 h
  by_cases h3 : r3 = k3
  · subst r3
    exact split4012 R d01 d03 d02 d04 d13 d12 d14 d23.symm d34 d24 h.flipU
  by_cases h4 : r3 = k4
  · subst r3
    exact split4014 R d01 d02 d03 d04 d12 d13 d14 d23 d24 d34 h
  let k5 := r3
  have d05 : k0 ≠ k5 := Ne.symm h0
  have d15 : k1 ≠ k5 := Ne.symm h1
  have d25 : k2 ≠ k5 := Ne.symm h2
  have d35 : k3 ≠ k5 := Ne.symm h3
  have d45 : k4 ≠ k5 := Ne.symm h4
  exact split4015 R d01 d02 d03 d04 d05 d12 d13 d14 d15 d23 d24 d25 d34 d35 d45 h

private theorem split045 (R : Rules V D) {k0 k1 k2 k3 k4 k5 r3 r4 : Fin D}
    (d01 : k0 ≠ k1) (d02 : k0 ≠ k2) (d03 : k0 ≠ k3) (d04 : k0 ≠ k4) (d05 : k0 ≠ k5) (d12 : k1 ≠ k2) (d13 : k1 ≠ k3) (d14 : k1 ≠ k4) (d15 : k1 ≠ k5) (d23 : k2 ≠ k3) (d24 : k2 ≠ k4) (d25 : k2 ≠ k5) (d34 : k3 ≠ k4) (d35 : k3 ≠ k5) (d45 : k4 ≠ k5)
    (h : Bad V k0 k4 k5 r3 r4 k0 k1 k2 k3) : False := by
  by_cases h0 : r3 = k0
  · subst r3
    exact h.legal.2.2.2.2.2.1 rfl
  by_cases h1 : r3 = k1
  · subst r3
    exact h.legal.2.2.2.2.2.2.1 rfl
  by_cases h2 : r3 = k2
  · subst r3
    exact split0452 R d01 d02 d03 d04 d05 d12 d13 d14 d15 d23 d24 d25 d34 d35 d45 h
  by_cases h3 : r3 = k3
  · subst r3
    exact split0452 R d01 d03 d02 d04 d05 d13 d12 d14 d15 d23.symm d34 d35 d24 d25 d45 h.flipU
  by_cases h4 : r3 = k4
  · subst r3
    exact split0454 R d01 d02 d03 d04 d05 d12 d13 d14 d15 d23 d24 d25 d34 d35 d45 h
  by_cases h5 : r3 = k5
  · subst r3
    exact h.legal.2.2.1 rfl
  let k6 := r3
  have d06 : k0 ≠ k6 := Ne.symm h0
  have d16 : k1 ≠ k6 := Ne.symm h1
  have d26 : k2 ≠ k6 := Ne.symm h2
  have d36 : k3 ≠ k6 := Ne.symm h3
  have d46 : k4 ≠ k6 := Ne.symm h4
  have d56 : k5 ≠ k6 := Ne.symm h5
  exact split0456 R d01 d02 d03 d04 d05 d06 d12 d13 d14 d15 d16 d23 d24 d25 d26 d34 d35 d36 d45 d46 d56 h

private theorem split042 (R : Rules V D) {k0 k1 k2 k3 k4 r3 r4 : Fin D}
    (d01 : k0 ≠ k1) (d02 : k0 ≠ k2) (d03 : k0 ≠ k3) (d04 : k0 ≠ k4) (d12 : k1 ≠ k2) (d13 : k1 ≠ k3) (d14 : k1 ≠ k4) (d23 : k2 ≠ k3) (d24 : k2 ≠ k4) (d34 : k3 ≠ k4)
    (h : Bad V k0 k4 k2 r3 r4 k0 k1 k2 k3) : False := by
  by_cases h0 : r3 = k0
  · subst r3
    exact h.legal.2.2.2.2.2.1 rfl
  by_cases h1 : r3 = k1
  · subst r3
    exact h.legal.2.2.2.2.2.2.1 rfl
  by_cases h2 : r3 = k2
  · subst r3
    exact h.legal.2.2.1 rfl
  by_cases h3 : r3 = k3
  · subst r3
    exact split0423 R d01 d02 d03 d04 d12 d13 d14 d23 d24 d34 h
  by_cases h4 : r3 = k4
  · subst r3
    exact split0424 R d01 d02 d03 d04 d12 d13 d14 d23 d24 d34 h
  let k5 := r3
  have d05 : k0 ≠ k5 := Ne.symm h0
  have d15 : k1 ≠ k5 := Ne.symm h1
  have d25 : k2 ≠ k5 := Ne.symm h2
  have d35 : k3 ≠ k5 := Ne.symm h3
  have d45 : k4 ≠ k5 := Ne.symm h4
  exact split0425 R d01 d02 d03 d04 d05 d12 d13 d14 d15 d23 d24 d25 d34 d35 d45 h

private theorem split041 (R : Rules V D) {k0 k1 k2 k3 k4 r3 r4 : Fin D}
    (d01 : k0 ≠ k1) (d02 : k0 ≠ k2) (d03 : k0 ≠ k3) (d04 : k0 ≠ k4) (d12 : k1 ≠ k2) (d13 : k1 ≠ k3) (d14 : k1 ≠ k4) (d23 : k2 ≠ k3) (d24 : k2 ≠ k4) (d34 : k3 ≠ k4)
    (h : Bad V k0 k4 k1 r3 r4 k0 k1 k2 k3) : False := by
  by_cases h0 : r3 = k0
  · subst r3
    exact h.legal.2.2.2.2.2.1 rfl
  by_cases h1 : r3 = k1
  · subst r3
    exact h.legal.2.2.1 rfl
  by_cases h2 : r3 = k2
  · subst r3
    exact split0412 R d01 d02 d03 d04 d12 d13 d14 d23 d24 d34 h
  by_cases h3 : r3 = k3
  · subst r3
    exact split0412 R d01 d03 d02 d04 d13 d12 d14 d23.symm d34 d24 h.flipU
  by_cases h4 : r3 = k4
  · subst r3
    exact split0414 R d01 d02 d03 d04 d12 d13 d14 d23 d24 d34 h
  let k5 := r3
  have d05 : k0 ≠ k5 := Ne.symm h0
  have d15 : k1 ≠ k5 := Ne.symm h1
  have d25 : k2 ≠ k5 := Ne.symm h2
  have d35 : k3 ≠ k5 := Ne.symm h3
  have d45 : k4 ≠ k5 := Ne.symm h4
  exact split0415 R d01 d02 d03 d04 d05 d12 d13 d14 d15 d23 d24 d25 d34 d35 d45 h

private theorem split040 (R : Rules V D) {k0 k1 k2 k3 k4 r3 r4 : Fin D}
    (d01 : k0 ≠ k1) (d02 : k0 ≠ k2) (d03 : k0 ≠ k3) (d04 : k0 ≠ k4) (d12 : k1 ≠ k2) (d13 : k1 ≠ k3) (d14 : k1 ≠ k4) (d23 : k2 ≠ k3) (d24 : k2 ≠ k4) (d34 : k3 ≠ k4)
    (h : Bad V k0 k4 k0 r3 r4 k0 k1 k2 k3) : False := by
  by_cases h0 : r3 = k0
  · subst r3
    exact h.legal.2.2.1 rfl
  by_cases h1 : r3 = k1
  · subst r3
    exact h.legal.2.2.2.2.2.2.1 rfl
  by_cases h2 : r3 = k2
  · subst r3
    exact split0402 R d01 d02 d03 d04 d12 d13 d14 d23 d24 d34 h
  by_cases h3 : r3 = k3
  · subst r3
    exact split0402 R d01 d03 d02 d04 d13 d12 d14 d23.symm d34 d24 h.flipU
  by_cases h4 : r3 = k4
  · subst r3
    exact split0404 R d01 d02 d03 d04 d12 d13 d14 d23 d24 d34 h
  let k5 := r3
  have d05 : k0 ≠ k5 := Ne.symm h0
  have d15 : k1 ≠ k5 := Ne.symm h1
  have d25 : k2 ≠ k5 := Ne.symm h2
  have d35 : k3 ≠ k5 := Ne.symm h3
  have d45 : k4 ≠ k5 := Ne.symm h4
  exact split0405 R d01 d02 d03 d04 d05 d12 d13 d14 d15 d23 d24 d25 d34 d35 d45 h

private theorem split024 (R : Rules V D) {k0 k1 k2 k3 k4 r3 r4 : Fin D}
    (d01 : k0 ≠ k1) (d02 : k0 ≠ k2) (d03 : k0 ≠ k3) (d04 : k0 ≠ k4) (d12 : k1 ≠ k2) (d13 : k1 ≠ k3) (d14 : k1 ≠ k4) (d23 : k2 ≠ k3) (d24 : k2 ≠ k4) (d34 : k3 ≠ k4)
    (h : Bad V k0 k2 k4 r3 r4 k0 k1 k2 k3) : False := by
  by_cases h0 : r3 = k0
  · subst r3
    exact h.legal.2.2.2.2.2.1 rfl
  by_cases h1 : r3 = k1
  · subst r3
    exact h.legal.2.2.2.2.2.2.1 rfl
  by_cases h2 : r3 = k2
  · subst r3
    exact split0242 R d01 d02 d03 d04 d12 d13 d14 d23 d24 d34 h
  by_cases h3 : r3 = k3
  · subst r3
    exact split0243 R d01 d02 d03 d04 d12 d13 d14 d23 d24 d34 h
  by_cases h4 : r3 = k4
  · subst r3
    exact h.legal.2.2.1 rfl
  let k5 := r3
  have d05 : k0 ≠ k5 := Ne.symm h0
  have d15 : k1 ≠ k5 := Ne.symm h1
  have d25 : k2 ≠ k5 := Ne.symm h2
  have d35 : k3 ≠ k5 := Ne.symm h3
  have d45 : k4 ≠ k5 := Ne.symm h4
  exact split0245 R d01 d02 d03 d04 d05 d12 d13 d14 d15 d23 d24 d25 d34 d35 d45 h

private theorem split023 (R : Rules V D) {k0 k1 k2 k3 r3 r4 : Fin D}
    (d01 : k0 ≠ k1) (d02 : k0 ≠ k2) (d03 : k0 ≠ k3) (d12 : k1 ≠ k2) (d13 : k1 ≠ k3) (d23 : k2 ≠ k3)
    (h : Bad V k0 k2 k3 r3 r4 k0 k1 k2 k3) : False := by
  by_cases h0 : r3 = k0
  · subst r3
    exact h.legal.2.2.2.2.2.1 rfl
  by_cases h1 : r3 = k1
  · subst r3
    exact h.legal.2.2.2.2.2.2.1 rfl
  by_cases h2 : r3 = k2
  · subst r3
    exact split0232 R d01 d02 d03 d12 d13 d23 h
  by_cases h3 : r3 = k3
  · subst r3
    exact h.legal.2.2.1 rfl
  let k4 := r3
  have d04 : k0 ≠ k4 := Ne.symm h0
  have d14 : k1 ≠ k4 := Ne.symm h1
  have d24 : k2 ≠ k4 := Ne.symm h2
  have d34 : k3 ≠ k4 := Ne.symm h3
  exact split0234 R d01 d02 d03 d04 d12 d13 d14 d23 d24 d34 h

private theorem split021 (R : Rules V D) {k0 k1 k2 k3 r3 r4 : Fin D}
    (d01 : k0 ≠ k1) (d02 : k0 ≠ k2) (d03 : k0 ≠ k3) (d12 : k1 ≠ k2) (d13 : k1 ≠ k3) (d23 : k2 ≠ k3)
    (h : Bad V k0 k2 k1 r3 r4 k0 k1 k2 k3) : False := by
  by_cases h0 : r3 = k0
  · subst r3
    exact h.legal.2.2.2.2.2.1 rfl
  by_cases h1 : r3 = k1
  · subst r3
    exact h.legal.2.2.1 rfl
  by_cases h2 : r3 = k2
  · subst r3
    exact split0212 R d01 d02 d03 d12 d13 d23 h
  by_cases h3 : r3 = k3
  · subst r3
    exact split0213 R d01 d02 d03 d12 d13 d23 h
  let k4 := r3
  have d04 : k0 ≠ k4 := Ne.symm h0
  have d14 : k1 ≠ k4 := Ne.symm h1
  have d24 : k2 ≠ k4 := Ne.symm h2
  have d34 : k3 ≠ k4 := Ne.symm h3
  exact split0214 R d01 d02 d03 d04 d12 d13 d14 d23 d24 d34 h

private theorem split020 (R : Rules V D) {k0 k1 k2 k3 r3 r4 : Fin D}
    (d01 : k0 ≠ k1) (d02 : k0 ≠ k2) (d03 : k0 ≠ k3) (d12 : k1 ≠ k2) (d13 : k1 ≠ k3) (d23 : k2 ≠ k3)
    (h : Bad V k0 k2 k0 r3 r4 k0 k1 k2 k3) : False := by
  by_cases h0 : r3 = k0
  · subst r3
    exact h.legal.2.2.1 rfl
  by_cases h1 : r3 = k1
  · subst r3
    exact h.legal.2.2.2.2.2.2.1 rfl
  by_cases h2 : r3 = k2
  · subst r3
    exact split0202 R d01 d02 d03 d12 d13 d23 h
  by_cases h3 : r3 = k3
  · subst r3
    exact split0203 R d01 d02 d03 d12 d13 d23 h
  let k4 := r3
  have d04 : k0 ≠ k4 := Ne.symm h0
  have d14 : k1 ≠ k4 := Ne.symm h1
  have d24 : k2 ≠ k4 := Ne.symm h2
  have d34 : k3 ≠ k4 := Ne.symm h3
  exact split0204 R d01 d02 d03 d04 d12 d13 d14 d23 d24 d34 h

private theorem split014 (R : Rules V D) {k0 k1 k2 k3 k4 r3 r4 : Fin D}
    (d01 : k0 ≠ k1) (d02 : k0 ≠ k2) (d03 : k0 ≠ k3) (d04 : k0 ≠ k4) (d12 : k1 ≠ k2) (d13 : k1 ≠ k3) (d14 : k1 ≠ k4) (d23 : k2 ≠ k3) (d24 : k2 ≠ k4) (d34 : k3 ≠ k4)
    (h : Bad V k0 k1 k4 r3 r4 k0 k1 k2 k3) : False := by
  by_cases h0 : r3 = k0
  · subst r3
    exact h.legal.2.2.2.2.2.1 rfl
  by_cases h1 : r3 = k1
  · subst r3
    exact h.legal.2.2.2.2.2.2.1 rfl
  by_cases h2 : r3 = k2
  · subst r3
    exact split0142 R d01 d02 d03 d04 d12 d13 d14 d23 d24 d34 h
  by_cases h3 : r3 = k3
  · subst r3
    exact split0142 R d01 d03 d02 d04 d13 d12 d14 d23.symm d34 d24 h.flipU
  by_cases h4 : r3 = k4
  · subst r3
    exact h.legal.2.2.1 rfl
  let k5 := r3
  have d05 : k0 ≠ k5 := Ne.symm h0
  have d15 : k1 ≠ k5 := Ne.symm h1
  have d25 : k2 ≠ k5 := Ne.symm h2
  have d35 : k3 ≠ k5 := Ne.symm h3
  have d45 : k4 ≠ k5 := Ne.symm h4
  exact split0145 R d01 d02 d03 d04 d05 d12 d13 d14 d15 d23 d24 d25 d34 d35 d45 h

private theorem split012 (R : Rules V D) {k0 k1 k2 k3 r3 r4 : Fin D}
    (d01 : k0 ≠ k1) (d02 : k0 ≠ k2) (d03 : k0 ≠ k3) (d12 : k1 ≠ k2) (d13 : k1 ≠ k3) (d23 : k2 ≠ k3)
    (h : Bad V k0 k1 k2 r3 r4 k0 k1 k2 k3) : False := by
  by_cases h0 : r3 = k0
  · subst r3
    exact h.legal.2.2.2.2.2.1 rfl
  by_cases h1 : r3 = k1
  · subst r3
    exact h.legal.2.2.2.2.2.2.1 rfl
  by_cases h2 : r3 = k2
  · subst r3
    exact h.legal.2.2.1 rfl
  by_cases h3 : r3 = k3
  · subst r3
    exact split0123 R d01 d02 d03 d12 d13 d23 h
  let k4 := r3
  have d04 : k0 ≠ k4 := Ne.symm h0
  have d14 : k1 ≠ k4 := Ne.symm h1
  have d24 : k2 ≠ k4 := Ne.symm h2
  have d34 : k3 ≠ k4 := Ne.symm h3
  exact split0124 R d01 d02 d03 d04 d12 d13 d14 d23 d24 d34 h

private theorem split010 (R : Rules V D) {k0 k1 k2 k3 r3 r4 : Fin D}
    (d01 : k0 ≠ k1) (d02 : k0 ≠ k2) (d03 : k0 ≠ k3) (d12 : k1 ≠ k2) (d13 : k1 ≠ k3) (d23 : k2 ≠ k3)
    (h : Bad V k0 k1 k0 r3 r4 k0 k1 k2 k3) : False := by
  by_cases h0 : r3 = k0
  · subst r3
    exact h.legal.2.2.1 rfl
  by_cases h1 : r3 = k1
  · subst r3
    exact h.legal.2.2.2.2.2.2.1 rfl
  by_cases h2 : r3 = k2
  · subst r3
    exact split0102 R d01 d02 d03 d12 d13 d23 h
  by_cases h3 : r3 = k3
  · subst r3
    exact split0102 R d01 d03 d02 d13 d12 d23.symm h.flipU
  let k4 := r3
  have d04 : k0 ≠ k4 := Ne.symm h0
  have d14 : k1 ≠ k4 := Ne.symm h1
  have d24 : k2 ≠ k4 := Ne.symm h2
  have d34 : k3 ≠ k4 := Ne.symm h3
  exact split0104 R d01 d02 d03 d04 d12 d13 d14 d23 d24 d34 h

private theorem split45 (R : Rules V D) {k0 k1 k2 k3 k4 k5 r2 r3 r4 : Fin D}
    (d01 : k0 ≠ k1) (d02 : k0 ≠ k2) (d03 : k0 ≠ k3) (d04 : k0 ≠ k4) (d05 : k0 ≠ k5) (d12 : k1 ≠ k2) (d13 : k1 ≠ k3) (d14 : k1 ≠ k4) (d15 : k1 ≠ k5) (d23 : k2 ≠ k3) (d24 : k2 ≠ k4) (d25 : k2 ≠ k5) (d34 : k3 ≠ k4) (d35 : k3 ≠ k5) (d45 : k4 ≠ k5)
    (h : Bad V k4 k5 r2 r3 r4 k0 k1 k2 k3) : False := by
  by_cases h0 : r2 = k0
  · subst r2
    exact split450 R d01 d02 d03 d04 d05 d12 d13 d14 d15 d23 d24 d25 d34 d35 d45 h
  by_cases h1 : r2 = k1
  · subst r2
    exact split450 R d01.symm d12 d13 d14 d15 d02 d03 d04 d05 d23 d24 d25 d34 d35 d45 h.flipT
  by_cases h2 : r2 = k2
  · subst r2
    exact split450 R d23 d02.symm d12.symm d24 d25 d03.symm d13.symm d34 d35 d01 d04 d05 d14 d15 d45 h.rev
  by_cases h3 : r2 = k3
  · subst r2
    exact split450 R d23.symm d03.symm d13.symm d34 d35 d02.symm d12.symm d24 d25 d01 d04 d05 d14 d15 d45 h.rev.flipT
  by_cases h4 : r2 = k4
  · subst r2
    exact split454 R d01 d02 d03 d04 d05 d12 d13 d14 d15 d23 d24 d25 d34 d35 d45 h
  by_cases h5 : r2 = k5
  · subst r2
    exact h.legal.2.1 rfl
  let k6 := r2
  have d06 : k0 ≠ k6 := Ne.symm h0
  have d16 : k1 ≠ k6 := Ne.symm h1
  have d26 : k2 ≠ k6 := Ne.symm h2
  have d36 : k3 ≠ k6 := Ne.symm h3
  have d46 : k4 ≠ k6 := Ne.symm h4
  have d56 : k5 ≠ k6 := Ne.symm h5
  exact split456 R d01 d02 d03 d04 d05 d06 d12 d13 d14 d15 d16 d23 d24 d25 d26 d34 d35 d36 d45 d46 d56 h

private theorem split40 (R : Rules V D) {k0 k1 k2 k3 k4 r2 r3 r4 : Fin D}
    (d01 : k0 ≠ k1) (d02 : k0 ≠ k2) (d03 : k0 ≠ k3) (d04 : k0 ≠ k4) (d12 : k1 ≠ k2) (d13 : k1 ≠ k3) (d14 : k1 ≠ k4) (d23 : k2 ≠ k3) (d24 : k2 ≠ k4) (d34 : k3 ≠ k4)
    (h : Bad V k4 k0 r2 r3 r4 k0 k1 k2 k3) : False := by
  by_cases h0 : r2 = k0
  · subst r2
    exact h.legal.2.1 rfl
  by_cases h1 : r2 = k1
  · subst r2
    exact split401 R d01 d02 d03 d04 d12 d13 d14 d23 d24 d34 h
  by_cases h2 : r2 = k2
  · subst r2
    exact split402 R d01 d02 d03 d04 d12 d13 d14 d23 d24 d34 h
  by_cases h3 : r2 = k3
  · subst r2
    exact split402 R d01 d03 d02 d04 d13 d12 d14 d23.symm d34 d24 h.flipU
  by_cases h4 : r2 = k4
  · subst r2
    exact split404 R d01 d02 d03 d04 d12 d13 d14 d23 d24 d34 h
  let k5 := r2
  have d05 : k0 ≠ k5 := Ne.symm h0
  have d15 : k1 ≠ k5 := Ne.symm h1
  have d25 : k2 ≠ k5 := Ne.symm h2
  have d35 : k3 ≠ k5 := Ne.symm h3
  have d45 : k4 ≠ k5 := Ne.symm h4
  exact split405 R d01 d02 d03 d04 d05 d12 d13 d14 d15 d23 d24 d25 d34 d35 d45 h

private theorem split04 (R : Rules V D) {k0 k1 k2 k3 k4 r2 r3 r4 : Fin D}
    (d01 : k0 ≠ k1) (d02 : k0 ≠ k2) (d03 : k0 ≠ k3) (d04 : k0 ≠ k4) (d12 : k1 ≠ k2) (d13 : k1 ≠ k3) (d14 : k1 ≠ k4) (d23 : k2 ≠ k3) (d24 : k2 ≠ k4) (d34 : k3 ≠ k4)
    (h : Bad V k0 k4 r2 r3 r4 k0 k1 k2 k3) : False := by
  by_cases h0 : r2 = k0
  · subst r2
    exact split040 R d01 d02 d03 d04 d12 d13 d14 d23 d24 d34 h
  by_cases h1 : r2 = k1
  · subst r2
    exact split041 R d01 d02 d03 d04 d12 d13 d14 d23 d24 d34 h
  by_cases h2 : r2 = k2
  · subst r2
    exact split042 R d01 d02 d03 d04 d12 d13 d14 d23 d24 d34 h
  by_cases h3 : r2 = k3
  · subst r2
    exact split042 R d01 d03 d02 d04 d13 d12 d14 d23.symm d34 d24 h.flipU
  by_cases h4 : r2 = k4
  · subst r2
    exact h.legal.2.1 rfl
  let k5 := r2
  have d05 : k0 ≠ k5 := Ne.symm h0
  have d15 : k1 ≠ k5 := Ne.symm h1
  have d25 : k2 ≠ k5 := Ne.symm h2
  have d35 : k3 ≠ k5 := Ne.symm h3
  have d45 : k4 ≠ k5 := Ne.symm h4
  exact split045 R d01 d02 d03 d04 d05 d12 d13 d14 d15 d23 d24 d25 d34 d35 d45 h

private theorem split02 (R : Rules V D) {k0 k1 k2 k3 r2 r3 r4 : Fin D}
    (d01 : k0 ≠ k1) (d02 : k0 ≠ k2) (d03 : k0 ≠ k3) (d12 : k1 ≠ k2) (d13 : k1 ≠ k3) (d23 : k2 ≠ k3)
    (h : Bad V k0 k2 r2 r3 r4 k0 k1 k2 k3) : False := by
  by_cases h0 : r2 = k0
  · subst r2
    exact split020 R d01 d02 d03 d12 d13 d23 h
  by_cases h1 : r2 = k1
  · subst r2
    exact split021 R d01 d02 d03 d12 d13 d23 h
  by_cases h2 : r2 = k2
  · subst r2
    exact h.legal.2.1 rfl
  by_cases h3 : r2 = k3
  · subst r2
    exact split023 R d01 d02 d03 d12 d13 d23 h
  let k4 := r2
  have d04 : k0 ≠ k4 := Ne.symm h0
  have d14 : k1 ≠ k4 := Ne.symm h1
  have d24 : k2 ≠ k4 := Ne.symm h2
  have d34 : k3 ≠ k4 := Ne.symm h3
  exact split024 R d01 d02 d03 d04 d12 d13 d14 d23 d24 d34 h

private theorem split01 (R : Rules V D) {k0 k1 k2 k3 r2 r3 r4 : Fin D}
    (d01 : k0 ≠ k1) (d02 : k0 ≠ k2) (d03 : k0 ≠ k3) (d12 : k1 ≠ k2) (d13 : k1 ≠ k3) (d23 : k2 ≠ k3)
    (h : Bad V k0 k1 r2 r3 r4 k0 k1 k2 k3) : False := by
  by_cases h0 : r2 = k0
  · subst r2
    exact split010 R d01 d02 d03 d12 d13 d23 h
  by_cases h1 : r2 = k1
  · subst r2
    exact h.legal.2.1 rfl
  by_cases h2 : r2 = k2
  · subst r2
    exact split012 R d01 d02 d03 d12 d13 d23 h
  by_cases h3 : r2 = k3
  · subst r2
    exact split012 R d01 d03 d02 d13 d12 d23.symm h.flipU
  let k4 := r2
  have d04 : k0 ≠ k4 := Ne.symm h0
  have d14 : k1 ≠ k4 := Ne.symm h1
  have d24 : k2 ≠ k4 := Ne.symm h2
  have d34 : k3 ≠ k4 := Ne.symm h3
  exact split014 R d01 d02 d03 d04 d12 d13 d14 d23 d24 d34 h

private theorem split4 (R : Rules V D) {k0 k1 k2 k3 k4 r1 r2 r3 r4 : Fin D}
    (d01 : k0 ≠ k1) (d02 : k0 ≠ k2) (d03 : k0 ≠ k3) (d04 : k0 ≠ k4) (d12 : k1 ≠ k2) (d13 : k1 ≠ k3) (d14 : k1 ≠ k4) (d23 : k2 ≠ k3) (d24 : k2 ≠ k4) (d34 : k3 ≠ k4)
    (h : Bad V k4 r1 r2 r3 r4 k0 k1 k2 k3) : False := by
  by_cases h0 : r1 = k0
  · subst r1
    exact split40 R d01 d02 d03 d04 d12 d13 d14 d23 d24 d34 h
  by_cases h1 : r1 = k1
  · subst r1
    exact split40 R d01.symm d12 d13 d14 d02 d03 d04 d23 d24 d34 h.flipT
  by_cases h2 : r1 = k2
  · subst r1
    exact split40 R d23 d02.symm d12.symm d24 d03.symm d13.symm d34 d01 d04 d14 h.rev
  by_cases h3 : r1 = k3
  · subst r1
    exact split40 R d23.symm d03.symm d13.symm d34 d02.symm d12.symm d24 d01 d04 d14 h.rev.flipT
  by_cases h4 : r1 = k4
  · subst r1
    exact h.legal.1 rfl
  let k5 := r1
  have d05 : k0 ≠ k5 := Ne.symm h0
  have d15 : k1 ≠ k5 := Ne.symm h1
  have d25 : k2 ≠ k5 := Ne.symm h2
  have d35 : k3 ≠ k5 := Ne.symm h3
  have d45 : k4 ≠ k5 := Ne.symm h4
  exact split45 R d01 d02 d03 d04 d05 d12 d13 d14 d15 d23 d24 d25 d34 d35 d45 h

private theorem split0 (R : Rules V D) {k0 k1 k2 k3 r1 r2 r3 r4 : Fin D}
    (d01 : k0 ≠ k1) (d02 : k0 ≠ k2) (d03 : k0 ≠ k3) (d12 : k1 ≠ k2) (d13 : k1 ≠ k3) (d23 : k2 ≠ k3)
    (h : Bad V k0 r1 r2 r3 r4 k0 k1 k2 k3) : False := by
  by_cases h0 : r1 = k0
  · subst r1
    exact h.legal.1 rfl
  by_cases h1 : r1 = k1
  · subst r1
    exact split01 R d01 d02 d03 d12 d13 d23 h
  by_cases h2 : r1 = k2
  · subst r1
    exact split02 R d01 d02 d03 d12 d13 d23 h
  by_cases h3 : r1 = k3
  · subst r1
    exact split02 R d01 d03 d02 d13 d12 d23.symm h.flipU
  let k4 := r1
  have d04 : k0 ≠ k4 := Ne.symm h0
  have d14 : k1 ≠ k4 := Ne.symm h1
  have d24 : k2 ≠ k4 := Ne.symm h2
  have d34 : k3 ≠ k4 := Ne.symm h3
  exact split04 R d01 d02 d03 d04 d12 d13 d14 d23 d24 d34 h

theorem noBad (R : Rules V D) {k0 k1 k2 k3 r0 r1 r2 r3 r4 : Fin D}
    (d01 : k0 ≠ k1) (d02 : k0 ≠ k2) (d03 : k0 ≠ k3) (d12 : k1 ≠ k2) (d13 : k1 ≠ k3) (d23 : k2 ≠ k3)
    (h : Bad V r0 r1 r2 r3 r4 k0 k1 k2 k3) : False := by
  by_cases h0 : r0 = k0
  · subst r0
    exact split0 R d01 d02 d03 d12 d13 d23 h
  by_cases h1 : r0 = k1
  · subst r0
    exact split0 R d01.symm d12 d13 d02 d03 d23 h.flipT
  by_cases h2 : r0 = k2
  · subst r0
    exact split0 R d23 d02.symm d12.symm d03.symm d13.symm d01 h.rev
  by_cases h3 : r0 = k3
  · subst r0
    exact split0 R d23.symm d03.symm d13.symm d02.symm d12.symm d01 h.rev.flipT
  let k4 := r0
  have d04 : k0 ≠ k4 := Ne.symm h0
  have d14 : k1 ≠ k4 := Ne.symm h1
  have d24 : k2 ≠ k4 := Ne.symm h2
  have d34 : k3 ≠ k4 := Ne.symm h3
  exact split4 R d01 d02 d03 d04 d12 d13 d14 d23 d24 d34 h

end V6.Row
