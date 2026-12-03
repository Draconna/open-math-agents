import OMAReductions.R_oeis_a337020_R1

/-! Rounded circle centers from Eckard Specht's Packomania square-packing tables.
Each integer (z) stores the center (quotient, remainder) of division by its grid scale.
The kernel checks the walls, pairwise separation, and the area bound after rounding.
-/

namespace A337020CompactPackings

open OMA.S_oeis_a337020

private def decodeCenters (scale : ℕ) (encoded : List ℕ) : List (ℤ × ℤ) :=
  encoded.map (fun n => ((n / scale : ℕ), (n % scale : ℕ)))

private theorem rational_certificate {n scale r : ℕ} (scalePositive : 0 < scale)
    (rPositive : 0 < r) (centers : List (ℤ × ℤ))
    (area : 1000000*scale^2 ≤ 3141592*n*r^2)
    (walls : centers.all (fun c =>
      decide ((r : ℤ) ≤ c.1 ∧ c.1 ≤ (scale : ℤ)-r ∧ (r : ℤ) ≤ c.2 ∧ c.2 ≤ (scale : ℤ)-r)) = true)
    (distances : centers.Pairwise (fun a b =>
      (2*(r : ℤ))^2 ≤ (a.1-b.1)^2+(a.2-b.2)^2)) : Packable n centers.length := by
  let t : ℝ := Real.sqrt n / scale
  have tNonneg : 0 ≤ t := div_nonneg (Real.sqrt_nonneg _) (by positivity)
  have scaleReal : (0:ℝ) < scale := by exact_mod_cast scalePositive
  have scaleSide : t * (scale : ℝ) = Real.sqrt n :=
    div_mul_cancel₀ _ scaleReal.ne'
  have areaReal : (1000000:ℝ)*(scale:ℝ)^2 ≤ 3141592*(n:ℝ)*(r:ℝ)^2 := by exact_mod_cast area
  have piArea : (3.141592:ℝ)*((n:ℝ)*(r:ℝ)^2) ≤ Real.pi*((n:ℝ)*(r:ℝ)^2) :=
    mul_le_mul_of_nonneg_right Real.pi_gt_d6.le (by positivity)
  have big : (scale:ℝ)^2 ≤ Real.pi*((n:ℝ)*(r:ℝ)^2) := by linarith
  have square : (Real.sqrt Real.pi * (Real.sqrt n*(r:ℝ)))^2 = Real.pi*((n:ℝ)*(r:ℝ)^2) := by
    rw [mul_pow, mul_pow, Real.sq_sqrt Real.pi_pos.le, Real.sq_sqrt (by positivity)]
  have largeSide : (scale:ℝ) ≤ Real.sqrt Real.pi * (Real.sqrt n*(r:ℝ)) :=
    (sq_le_sq₀ (by positivity) (by positivity)).mp (square ▸ big)
  have radiusPositive : 0 < radius := by unfold radius; positivity
  have lower : radius ≤ t*(r:ℝ) := by
    unfold radius t
    rw [div_le_iff₀ (Real.sqrt_pos.2 Real.pi_pos)]
    rw [show Real.sqrt (n : ℝ) / (scale : ℝ) * (r : ℝ) * Real.sqrt Real.pi =
      (Real.sqrt Real.pi * (Real.sqrt n*(r:ℝ))) / (scale:ℝ) by ring]
    exact (le_div_iff₀ scaleReal).2 (by simpa using largeSide)
  let packed (i : Fin centers.length) : ℝ × ℝ :=
    let c := centers.get i
    (t*(c.1:ℝ),t*(c.2:ℝ))
  refine ⟨packed,?_,?_⟩
  · intro i
    have onFile : centers.get i ∈ centers := List.getElem_mem i.isLt
    have isInside := decide_eq_true_eq.mp ((List.all_eq_true.mp walls) _ onFile)
    obtain ⟨xLow,xHigh,yLow,yHigh⟩ := isInside
    let c := centers.get i
    have xLower : (r:ℝ) ≤ (c.1:ℝ) := by exact_mod_cast xLow
    have xUpper : (c.1:ℝ) ≤ (scale:ℝ)-(r:ℝ) := by exact_mod_cast xHigh
    have yLower : (r:ℝ) ≤ (c.2:ℝ) := by exact_mod_cast yLow
    have yUpper : (c.2:ℝ) ≤ (scale:ℝ)-(r:ℝ) := by exact_mod_cast yHigh
    have scaleX := mul_le_mul_of_nonneg_left xUpper tNonneg
    have scaleY := mul_le_mul_of_nonneg_left yUpper tNonneg
    rw [mul_sub, scaleSide] at scaleX scaleY
    exact ⟨lower.trans (mul_le_mul_of_nonneg_left xLower tNonneg),
      scaleX.trans (sub_le_sub_left lower _),
      lower.trans (mul_le_mul_of_nonneg_left yLower tNonneg),
      scaleY.trans (sub_le_sub_left lower _)⟩
  · intro i j different
    let a := centers.get i
    let b := centers.get j
    have ordered : (2*(r:ℤ))^2 ≤ (a.1-b.1)^2+(a.2-b.2)^2 := by
      rcases lt_or_gt_of_ne different with lt | gt
      · exact List.pairwise_iff_get.mp distances i j lt
      · have reverse := List.pairwise_iff_get.mp distances j i gt
        change (2*(r:ℤ))^2 ≤ (b.1-a.1)^2+(b.2-a.2)^2 at reverse
        linarith only [reverse, show (b.1-a.1)^2+(b.2-a.2)^2 = (a.1-b.1)^2+(a.2-b.2)^2 by ring]
    have numeric : (2*(r:ℝ))^2 ≤ ((a.1:ℝ)-(b.1:ℝ))^2+((a.2:ℝ)-(b.2:ℝ))^2 := by
      exact_mod_cast ordered
    have scaled := mul_le_mul_of_nonneg_left numeric (sq_nonneg t)
    have compareRadius : (2*radius)^2 ≤ (2*(t*(r:ℝ)))^2 :=
      (sq_le_sq₀ (by positivity) (by positivity)).2 (by linarith)
    refine compareRadius.trans ?_
    change (2 * (t * (r:ℝ)))^2 ≤ (t*(a.1:ℝ)-t*(b.1:ℝ))^2+(t*(a.2:ℝ)-t*(b.2:ℝ))^2
    convert scaled using 1 <;> ring



set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem area40 : Packable 40 31 :=
  rational_certificate (scale := 695) (r := 62) (by decide) (by decide)
    (decodeCenters 695 [439997, 440121, 440245, 440459, 398173, 396567, 354281, 353817, 353941,
      352675, 310389, 309908, 267763, 267637, 266497, 266016, 222338, 204037,
      193335, 192069, 179835, 132679, 118907, 118587, 117768, 117641, 46499,
      46375, 43213, 43340, 43466]) (by decide) (by decide) (by decide)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem area42 : Packable 42 33 :=
  rational_certificate (scale := 436) (r := 38) (by decide) (by decide)
    (decodeCenters 436 [173566, 173642, 173718, 173794, 173926, 157292, 140430, 140506, 140582,
      140658, 140790, 124156, 107294, 107370, 107446, 107522, 107654, 91020,
      74310, 74234, 74158, 74518, 74386, 50026, 45496, 45420, 45138,
      41382, 16606, 16682, 16758, 16838, 16914]) (by decide) (by decide) (by decide)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem area44 : Packable 44 34 :=
  rational_certificate (scale := 188) (r := 16) (by decide) (by decide)
    (decodeCenters 188 [32352, 32414, 32476, 32508, 30879, 30941, 26532, 26594, 26640,
      26672, 25059, 22293, 20696, 20758, 20820, 20852, 19223, 16277,
      14680, 14742, 14804, 14836, 13207, 10441, 8860, 8906, 8968,
      9000, 4559, 4621, 3024, 3086, 3148, 3180]) (by decide) (by decide) (by decide)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem area45 : Packable 45 35 :=
  rational_certificate (scale := 190) (r := 16) (by decide) (by decide)
    (decodeCenters 190 [33076, 33108, 33140, 33172, 33234, 31683, 26996, 27028, 27060,
      27092, 27154, 25603, 20916, 20948, 20980, 21012, 21074, 19523,
      14836, 14868, 14900, 14932, 14994, 13443, 8954, 8986, 9018,
      9050, 9096, 4703, 3056, 3088, 3120, 3152, 3214]) (by decide) (by decide) (by decide)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem area46 : Packable 46 36 :=
  rational_certificate (scale := 60) (r := 5) (by decide) (by decide)
    (decodeCenters 60 [3305, 3315, 3325, 3335, 3345, 3355, 2705, 2715, 2725,
      2735, 2745, 2755, 2105, 2115, 2125, 2135, 2145, 2155,
      1505, 1515, 1525, 1535, 1545, 1555, 905, 915, 925,
      935, 945, 955, 305, 315, 325, 335, 345, 355]) (by decide) (by decide) (by decide)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem area48 : Packable 48 38 :=
  rational_certificate (scale := 184) (r := 15) (by decide) (by decide)
    (decodeCenters 184 [31111, 31163, 31213, 31265, 28377, 28479, 28060, 25591, 25745,
      25274, 25326, 22488, 22540, 22592, 19754, 19806, 19335, 19489,
      17020, 16703, 16601, 13815, 13969, 13917, 13867, 11183, 11081,
      10764, 8295, 8449, 7978, 8030, 3543, 3633, 2777, 2837,
      2867, 2927]) (by decide) (by decide) (by decide)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem area49 : Packable 49 39 :=
  rational_certificate (scale := 186) (r := 15) (by decide) (by decide)
    (decodeCenters 186 [31821, 31873, 31925, 31977, 28871, 28923, 28975, 26055, 26107,
      26159, 26211, 23105, 23157, 23209, 20289, 20341, 20393, 20445,
      17339, 17391, 17443, 14337, 14389, 14441, 14493, 11573, 11625,
      11677, 8571, 8623, 8675, 8727, 5807, 5859, 5911, 2805,
      2857, 2909, 2961]) (by decide) (by decide) (by decide)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem area51 : Packable 51 40 :=
  rational_certificate (scale := 1012) (r := 80) (by decide) (by decide)
    (decodeCenters 1012 [943264, 943542, 943826, 944116, 875155, 868796, 862443, 781344, 781906,
      782196, 781622, 712223, 705864, 699511, 618412, 618690, 618974, 619264,
      550303, 543944, 537591, 457054, 457344, 456492, 456770, 388383, 382024,
      360501, 294574, 295424, 277918, 225451, 221940, 222101, 132652, 99079,
      81192, 81353, 81513, 81673]) (by decide) (by decide) (by decide)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem area52 : Packable 52 41 :=
  rational_certificate (scale := 383) (r := 30) (by decide) (by decide)
    (decodeCenters 383 [135229, 135333, 135393, 135497, 125977, 123791, 123955, 112249, 112353,
      112413, 112517, 102997, 100811, 100975, 89269, 89373, 89433, 89537,
      80017, 77831, 77995, 66289, 66393, 66453, 66557, 57037, 55015,
      54851, 43309, 43413, 43473, 43577, 34057, 31871, 32035, 23143,
      14208, 11601, 11705, 11766, 11826]) (by decide) (by decide) (by decide)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem area53 : Packable 53 42 :=
  rational_certificate (scale := 129) (r := 10) (by decide) (by decide)
    (decodeCenters 129 [15361, 15397, 15434, 15470, 14218, 14254, 14291, 12781, 12817,
      12854, 12890, 11638, 11674, 11711, 10201, 10237, 10274, 10310,
      9058, 9094, 9131, 7621, 7657, 7694, 7730, 6478, 6514,
      6551, 5077, 5114, 5041, 5150, 3898, 3934, 3971, 2461,
      2497, 2534, 2570, 1318, 1354, 1391]) (by decide) (by decide) (by decide)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem area55 : Packable 55 43 :=
  rational_certificate (scale := 1183) (r := 90) (by decide) (by decide)
    (decodeCenters 1183 [1293109, 1293290, 1293471, 1293784, 1294112, 1202857, 1187157, 1081156, 1079660,
      1078986, 1079167, 1079348, 973034, 973347, 868232, 865537, 865044, 865225,
      864863, 760422, 758911, 680406, 669958, 654109, 652612, 546299, 545986,
      497133, 495767, 474836, 441169, 439672, 323557, 322718, 302011, 300648,
      225551, 204569, 127032, 106560, 106741, 107101, 107401]) (by decide) (by decide) (by decide)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem area56 : Packable 56 44 :=
  rational_certificate (scale := 411) (r := 31) (by decide) (by decide)
    (decodeCenters 411 [156211, 156273, 156336, 156398, 156506, 143819, 143711, 130729, 130791,
      130854, 131024, 130916, 117818, 117926, 104836, 104898, 104961, 105023,
      105131, 92336, 92444, 79416, 79479, 79354, 79649, 79541, 66962,
      61092, 57191, 57254, 56907, 54167, 39836, 35628, 34966, 35091,
      35028, 34744, 13879, 13121, 12803, 12866, 12928, 12994]) (by decide) (by decide) (by decide)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem area58 : Packable 58 46 :=
  rational_certificate (scale := 512) (r := 38) (by decide) (by decide)
    (decodeCenters 512 [242726, 242802, 242878, 242954, 243030, 243162, 223640, 203814, 203890,
      203966, 204042, 204118, 204250, 184728, 164978, 165054, 165130, 164902,
      165206, 165338, 145816, 125990, 126066, 126142, 126218, 126294, 126426,
      106904, 87306, 87230, 87154, 87078, 87514, 87382, 58766, 53476,
      53400, 53324, 53042, 48602, 19494, 19570, 19646, 19722, 19802,
      19878]) (by decide) (by decide) (by decide)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem area60 : Packable 60 47 :=
  rational_certificate (scale := 906) (r := 66) (by decide) (by decide)
    (decodeCenters 906 [761106, 761239, 761371, 761504, 761636, 761878, 711927, 656982, 657115,
      657247, 642057, 641382, 582376, 578525, 552726, 552859, 537627, 521790,
      518844, 459163, 458027, 452365, 433134, 398346, 395856, 392684, 368013,
      335945, 333003, 308332, 302670, 276264, 270602, 248651, 242083, 210921,
      186250, 183308, 182172, 145800, 125663, 122491, 120001, 59862, 60090,
      60320, 60542]) (by decide) (by decide) (by decide)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem area61 : Packable 61 48 :=
  rational_certificate (scale := 829) (r := 60) (by decide) (by decide)
    (decodeCenters 829 [637561, 637769, 637977, 638153, 607597, 587925, 588133, 570087, 541187,
      538081, 538289, 520243, 488445, 474957, 470399, 470607, 438601, 420555,
      420763, 420971, 370711, 370919, 371127, 367187, 321075, 321283, 317343,
      302645, 271439, 267499, 267707, 253009, 217655, 217863, 203165, 203373,
      168019, 168227, 153529, 149589, 118383, 103685, 99745, 99953, 50495,
      49901, 50109, 50317]) (by decide) (by decide) (by decide)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem area62 : Packable 62 49 :=
  rational_certificate (scale := 1200) (r := 86) (by decide) (by decide)
    (decodeCenters 1200 [1336886, 1337184, 1337482, 1337715, 1337887, 1233835, 1234133, 1185198, 1133914,
      1130486, 1130784, 1081849, 1082147, 1027435, 978500, 978798, 927514, 924086,
      875151, 875449, 875747, 771802, 772100, 772398, 721114, 668751, 669049,
      669347, 619286, 565700, 565998, 516235, 514714, 462649, 462947, 412886,
      413184, 359598, 309835, 310133, 308314, 256547, 206486, 206784, 207082,
      105475, 103435, 103733, 104031]) (by decide) (by decide) (by decide)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem area63 : Packable 63 50 :=
  rational_certificate (scale := 956) (r := 68) (by decide) (by decide)
    (decodeCenters 956 [848996, 849234, 849487, 849623, 849816, 799648, 785063, 756987, 720408,
      718024, 718261, 691861, 664352, 653371, 653134, 599226, 589438, 588245,
      587052, 534336, 522399, 522635, 522162, 457036, 457509, 457745, 457273,
      392146, 392619, 392383, 381376, 327020, 326301, 325582, 316250, 261174,
      261411, 251360, 223421, 196285, 196048, 194608, 158531, 129247, 115152,
      65076, 65314, 65567, 65703, 65896]) (by decide) (by decide) (by decide)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem area64 : Packable 64 52 :=
  rational_certificate (scale := 212) (r := 15) (by decide) (by decide)
    (decodeCenters 212 [41779, 41831, 41883, 41935, 38625, 38677, 38729, 38781, 35419,
      35471, 35523, 35575, 32053, 32105, 32157, 32209, 28847, 28899,
      28951, 29003, 25693, 25745, 25797, 25849, 22487, 22539, 22591,
      22643, 19333, 19385, 19437, 19489, 16127, 16179, 16231, 16283,
      12973, 13025, 13077, 13129, 9555, 9607, 9659, 9711, 6401,
      6453, 6505, 6557, 3195, 3247, 3299, 3351]) (by decide) (by decide) (by decide)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem area66 : Packable 66 53 :=
  rational_certificate (scale := 676) (r := 47) (by decide) (by decide)
    (decodeCenters 676 [425251, 425411, 425574, 425738, 425833, 393044, 393208, 390855, 361354,
      361518, 361613, 358489, 356299, 329664, 326799, 323933, 297974, 298069,
      295109, 292079, 292243, 263419, 260389, 260553, 233849, 229022, 228535,
      228699, 228187, 196169, 196333, 194467, 169629, 164315, 164479, 162613,
      160071, 132625, 130083, 128893, 106085, 100095, 98229, 96527, 96363,
      66375, 64673, 63833, 41864, 31819, 31979, 32143, 32307]) (by decide) (by decide) (by decide)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem area68 : Packable 68 54 :=
  rational_certificate (scale := 774) (r := 53) (by decide) (by decide)
    (decodeCenters 774 [558107, 558293, 558399, 558591, 558775, 522891, 517952, 517661, 476063,
      476249, 476355, 476547, 476731, 440847, 435908, 434843, 393245, 393431,
      393537, 393729, 393913, 358029, 353864, 352799, 311201, 311387, 311493,
      311685, 311869, 275985, 271820, 270755, 229157, 229343, 229449, 229825,
      228867, 193941, 189002, 181740, 147413, 147113, 147781, 143435, 112690,
      112796, 106958, 73064, 64963, 46500, 41232, 41428, 41535, 41641]) (by decide) (by decide) (by decide)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem area69 : Packable 69 55 :=
  rational_certificate (scale := 838) (r := 57) (by decide) (by decide)
    (decodeCenters 838 [654535, 654735, 654849, 655049, 655259, 617444, 608545, 608859, 559003,
      559203, 559317, 559517, 559727, 521912, 513013, 513327, 463471, 463671,
      463785, 463985, 464195, 426380, 417795, 417481, 367939, 368139, 368253,
      368453, 368663, 330848, 321949, 322263, 272407, 272721, 272921, 272607,
      273131, 235316, 226417, 226731, 176875, 177075, 177189, 177389, 177599,
      139784, 130885, 131199, 94170, 53696, 54406, 47980, 48180, 48294,
      48408]) (by decide) (by decide) (by decide)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem area70 : Packable 70 56 :=
  rational_certificate (scale := 252) (r := 17) (by decide) (by decide)
    (decodeCenters 252 [59237, 59299, 59362, 59424, 55740, 55802, 55865, 55927, 50669,
      50731, 50794, 50856, 47359, 47172, 47234, 47297, 42101, 42163,
      42226, 42288, 38604, 38666, 38729, 38791, 33595, 33658, 33720,
      33533, 30223, 30036, 30098, 30161, 24965, 25027, 25090, 25152,
      21468, 21530, 21593, 21655, 16459, 16522, 16584, 16397, 12900,
      12962, 13025, 13087, 7829, 7891, 7954, 8016, 4332, 4394,
      4457, 4519]) (by decide) (by decide) (by decide)

theorem listed_packings (n k : ℕ)
    (membership : (n,k) ∈ ([(40,31), (42,33), (44,34), (45,35), (46,36), (48,38), (49,39), (51,40), (52,41), (53,42), (55,43), (56,44), (58,46), (60,47), (61,48), (62,49), (63,50), (64,52), (66,53), (68,54), (69,55), (70,56)] : List (ℕ × ℕ))) :
    Packable n k := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at membership
  rcases membership with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact area40
  · exact area42
  · exact area44
  · exact area45
  · exact area46
  · exact area48
  · exact area49
  · exact area51
  · exact area52
  · exact area53
  · exact area55
  · exact area56
  · exact area58
  · exact area60
  · exact area61
  · exact area62
  · exact area63
  · exact area64
  · exact area66
  · exact area68
  · exact area69
  · exact area70

end A337020CompactPackings

theorem OMA.solution : OMA.R_oeis_a337020_R1.H1 :=
  A337020CompactPackings.listed_packings

