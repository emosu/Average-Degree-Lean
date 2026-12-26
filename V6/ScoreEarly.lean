import V6.UniformDefs

/-! Exact polynomial identities on the indicated rectangles. -/
namespace V6.Uniform
set_option maxHeartbeats 30000000
set_option maxRecDepth 10000

theorem early12_0 (s : ℝ) (hl : 2 / 3 ≤ s) (hh : s < 1) :
    0 < earlyScore 12 s 0 := by
  have h : earlyScore 12 s 0 =
    ((346795583 / 2364899328)) * (1 - s)^3 +
    ((14244038257 / 17342595072)) * (s - 2 / 3) * (1 - s)^2 +
    ((103654451 / 80289792)) * (s - 2 / 3)^2 * (1 - s) +
    ((41329415 / 71368704)) * (s - 2 / 3)^3 := by
    norm_num [earlyScore]
    simp only [cleared, M, d, numN, fN, exclN, numX, denN, destN, Bool.false_eq_true, if_false, if_true]
    ring
  rw [h]
  have h₁ := sub_nonneg.mpr hl
  have h₂ := sub_pos.mpr hh
  positivity

theorem early12_1 (s : ℝ) (hl : 2 / 3 ≤ s) (hh : s < 1) :
    0 < earlyScore 12 s s := by
  have h : earlyScore 12 s s =
    ((402192271 / 2364899328)) * (1 - s)^3 +
    ((16256286929 / 17342595072)) * (s - 2 / 3) * (1 - s)^2 +
    ((536045857 / 361304064)) * (s - 2 / 3)^2 * (1 - s) +
    ((120179959 / 175177728)) * (s - 2 / 3)^3 := by
    norm_num [earlyScore]
    simp only [cleared, M, d, numN, fN, exclN, numX, denN, destN, Bool.false_eq_true, if_false, if_true]
    ring
  rw [h]
  have h₁ := sub_nonneg.mpr hl
  have h₂ := sub_pos.mpr hh
  positivity

theorem early13_0 (s : ℝ) (hl : 23 / 36 ≤ s) (hh : s < 1) :
    0 < earlyScore 13 s 0 := by
  have h : earlyScore 13 s 0 =
    ((1166087744487 / 15792546758560)) * (1 - s)^3 +
    ((8020570454163 / 19740683448200)) * (s - 23 / 36) * (1 - s)^2 +
    ((1518836025402 / 2467585431025)) * (s - 23 / 36)^2 * (1 - s) +
    ((119665475388 / 493517086205)) * (s - 23 / 36)^3 := by
    norm_num [earlyScore]
    simp only [cleared, M, d, numN, fN, exclN, numX, denN, destN, Bool.false_eq_true, if_false, if_true]
    ring
  rw [h]
  have h₁ := sub_nonneg.mpr hl
  have h₂ := sub_pos.mpr hh
  positivity

theorem early13_1 (s : ℝ) (hl : 23 / 36 ≤ s) (hh : s < 1) :
    0 < earlyScore 13 s s := by
  have h : earlyScore 13 s s =
    ((2187297846639 / 15792546758560)) * (1 - s)^3 +
    ((14160054694563 / 19740683448200)) * (s - 23 / 36) * (1 - s)^2 +
    ((2774352576942 / 2467585431025)) * (s - 23 / 36)^2 * (1 - s) +
    ((23549257332 / 44865189655)) * (s - 23 / 36)^3 := by
    norm_num [earlyScore]
    simp only [cleared, M, d, numN, fN, exclN, numX, denN, destN, Bool.false_eq_true, if_false, if_true]
    ring
  rw [h]
  have h₁ := sub_nonneg.mpr hl
  have h₂ := sub_pos.mpr hh
  positivity

theorem early14_0 (s : ℝ) (hl : 11 / 18 ≤ s) (hh : s < 1) :
    0 < earlyScore 14 s 0 := by
  have h : earlyScore 14 s 0 =
    ((11881525209 / 324673592320)) * (1 - s)^3 +
    ((66604563117 / 357140951552)) * (s - 11 / 18) * (1 - s)^2 +
    ((464915922993 / 1785704757760)) * (s - 11 / 18)^2 * (1 - s) +
    ((66029766219 / 892852378880)) * (s - 11 / 18)^3 := by
    norm_num [earlyScore]
    simp only [cleared, M, d, numN, fN, exclN, numX, denN, destN, Bool.false_eq_true, if_false, if_true]
    ring
  rw [h]
  have h₁ := sub_nonneg.mpr hl
  have h₂ := sub_pos.mpr hh
  positivity

theorem early14_1 (s : ℝ) (hl : 11 / 18 ≤ s) (hh : s < 1) :
    0 < earlyScore 14 s s := by
  have h : earlyScore 14 s s =
    ((29488411049 / 324673592320)) * (1 - s)^3 +
    ((3175911141 / 7288590848)) * (s - 11 / 18) * (1 - s)^2 +
    ((1183264470513 / 1785704757760)) * (s - 11 / 18)^2 * (1 - s) +
    ((270039094299 / 892852378880)) * (s - 11 / 18)^3 := by
    norm_num [earlyScore]
    simp only [cleared, M, d, numN, fN, exclN, numX, denN, destN, Bool.false_eq_true, if_false, if_true]
    ring
  rw [h]
  have h₁ := sub_nonneg.mpr hl
  have h₂ := sub_pos.mpr hh
  positivity

theorem early15_0 (s : ℝ) (hl : 7 / 12 ≤ s) (hh : s < 1) :
    0 < earlyScore 15 s 0 := by
  have h : earlyScore 15 s 0 =
    ((19877636558237 / 206739843750000)) * (1 - s)^3 +
    ((2234006321831 / 5742773437500)) * (s - 7 / 12) * (1 - s)^2 +
    ((700944051734 / 1435693359375)) * (s - 7 / 12)^2 * (1 - s) +
    ((26707879552 / 159521484375)) * (s - 7 / 12)^3 := by
    norm_num [earlyScore]
    simp only [cleared, M, d, numN, fN, exclN, numX, denN, destN, Bool.false_eq_true, if_false, if_true]
    ring
  rw [h]
  have h₁ := sub_nonneg.mpr hl
  have h₂ := sub_pos.mpr hh
  positivity

theorem early15_1 (s : ℝ) (hl : 7 / 12 ≤ s) (hh : s < 1) :
    0 < earlyScore 15 s s := by
  have h : earlyScore 15 s s =
    ((60229403072911 / 620219531250000)) * (1 - s)^3 +
    ((6309872982493 / 17228320312500)) * (s - 7 / 12) * (1 - s)^2 +
    ((637504065934 / 1435693359375)) * (s - 7 / 12)^2 * (1 - s) +
    ((234608596768 / 1435693359375)) * (s - 7 / 12)^3 := by
    norm_num [earlyScore]
    simp only [cleared, M, d, numN, fN, exclN, numX, denN, destN, Bool.false_eq_true, if_false, if_true]
    ring
  rw [h]
  have h₁ := sub_nonneg.mpr hl
  have h₂ := sub_pos.mpr hh
  positivity

theorem early16_0 (s : ℝ) (hl : 5 / 9 ≤ s) (hh : s < 1) :
    0 < earlyScore 16 s 0 := by
  have h : earlyScore 16 s 0 =
    ((303549621741 / 4157528342528)) * (1 - s)^3 +
    ((5823894680919 / 20787641712640)) * (s - 5 / 9) * (1 - s)^2 +
    ((1396883685519 / 4157528342528)) * (s - 5 / 9)^2 * (1 - s) +
    ((2333460763413 / 20787641712640)) * (s - 5 / 9)^3 := by
    norm_num [earlyScore]
    simp only [cleared, M, d, numN, fN, exclN, numX, denN, destN, Bool.false_eq_true, if_false, if_true]
    ring
  rw [h]
  have h₁ := sub_nonneg.mpr hl
  have h₂ := sub_pos.mpr hh
  positivity

theorem early16_1 (s : ℝ) (hl : 5 / 9 ≤ s) (hh : s < 1) :
    0 < earlyScore 16 s s := by
  have h : earlyScore 16 s s =
    ((322938681741 / 4157528342528)) * (1 - s)^3 +
    ((5196560048919 / 20787641712640)) * (s - 5 / 9) * (1 - s)^2 +
    ((1012356247599 / 4157528342528)) * (s - 5 / 9)^2 * (1 - s) +
    ((1470663019413 / 20787641712640)) * (s - 5 / 9)^3 := by
    norm_num [earlyScore]
    simp only [cleared, M, d, numN, fN, exclN, numX, denN, destN, Bool.false_eq_true, if_false, if_true]
    ring
  rw [h]
  have h₁ := sub_nonneg.mpr hl
  have h₂ := sub_pos.mpr hh
  positivity

theorem early17_0 (s : ℝ) (hl : 19 / 36 ≤ s) (hh : s < 1) :
    0 < earlyScore 17 s 0 := by
  have h : earlyScore 17 s 0 =
    ((722540131977 / 10435733131736)) * (1 - s)^3 +
    ((7971157660311 / 28698266112274)) * (s - 19 / 36) * (1 - s)^2 +
    ((471373752240 / 1304466641467)) * (s - 19 / 36)^2 * (1 - s) +
    ((2141518763088 / 14349133056137)) * (s - 19 / 36)^3 := by
    norm_num [earlyScore]
    simp only [cleared, M, d, numN, fN, exclN, numX, denN, destN, Bool.false_eq_true, if_false, if_true]
    ring
  rw [h]
  have h₁ := sub_nonneg.mpr hl
  have h₂ := sub_pos.mpr hh
  positivity

theorem early17_1 (s : ℝ) (hl : 19 / 36 ≤ s) (hh : s < 1) :
    0 < earlyScore 17 s s := by
  have h : earlyScore 17 s s =
    ((8303447471483 / 114793064449096)) * (1 - s)^3 +
    ((5967484298535 / 28698266112274)) * (s - 19 / 36) * (1 - s)^2 +
    ((2092033984320 / 14349133056137)) * (s - 19 / 36)^2 * (1 - s) +
    ((179848705104 / 14349133056137)) * (s - 19 / 36)^3 := by
    norm_num [earlyScore]
    simp only [cleared, M, d, numN, fN, exclN, numX, denN, destN, Bool.false_eq_true, if_false, if_true]
    ring
  rw [h]
  have h₁ := sub_nonneg.mpr hl
  have h₂ := sub_pos.mpr hh
  positivity

end V6.Uniform
