import CheckedSmall

private theorem largeStartCheckedFrom1 : checkedBetween (fun i => witness / i) 1 3 :=
  checkedBetween_of_fin (fun i => witness / i) 1 2 (by decide +kernel)

private theorem largeStartCheckedFrom3 : checkedBetween (fun i => witness / i) 3 5 :=
  checkedBetween_of_fin (fun i => witness / i) 3 2 (by decide +kernel)

private theorem largeStartCheckedFrom5 : checkedBetween (fun i => witness / i) 5 7 :=
  checkedBetween_of_fin (fun i => witness / i) 5 2 (by decide +kernel)

private theorem largeStartCheckedFrom7 : checkedBetween (fun i => witness / i) 7 9 :=
  checkedBetween_of_fin (fun i => witness / i) 7 2 (by decide +kernel)

private theorem largeStartCheckedFrom9 : checkedBetween (fun i => witness / i) 9 11 :=
  checkedBetween_of_fin (fun i => witness / i) 9 2 (by decide +kernel)

private theorem largeStartCheckedFrom11 : checkedBetween (fun i => witness / i) 11 13 :=
  checkedBetween_of_fin (fun i => witness / i) 11 2 (by decide +kernel)

private theorem largeStartCheckedFrom13 : checkedBetween (fun i => witness / i) 13 15 :=
  checkedBetween_of_fin (fun i => witness / i) 13 2 (by decide +kernel)

private theorem largeStartCheckedFrom15 : checkedBetween (fun i => witness / i) 15 17 :=
  checkedBetween_of_fin (fun i => witness / i) 15 2 (by decide +kernel)

private theorem largeStartCheckedFrom17 : checkedBetween (fun i => witness / i) 17 19 :=
  checkedBetween_of_fin (fun i => witness / i) 17 2 (by decide +kernel)

private theorem largeStartCheckedFrom19 : checkedBetween (fun i => witness / i) 19 21 :=
  checkedBetween_of_fin (fun i => witness / i) 19 2 (by decide +kernel)

private theorem largeStartCheckedFrom21 : checkedBetween (fun i => witness / i) 21 23 :=
  checkedBetween_of_fin (fun i => witness / i) 21 2 (by decide +kernel)

private theorem largeStartCheckedFrom23 : checkedBetween (fun i => witness / i) 23 25 :=
  checkedBetween_of_fin (fun i => witness / i) 23 2 (by decide +kernel)

private theorem largeStartCheckedFrom25 : checkedBetween (fun i => witness / i) 25 27 :=
  checkedBetween_of_fin (fun i => witness / i) 25 2 (by decide +kernel)

private theorem largeStartCheckedFrom27 : checkedBetween (fun i => witness / i) 27 29 :=
  checkedBetween_of_fin (fun i => witness / i) 27 2 (by decide +kernel)

private theorem largeStartCheckedFrom29 : checkedBetween (fun i => witness / i) 29 31 :=
  checkedBetween_of_fin (fun i => witness / i) 29 2 (by decide +kernel)

private theorem largeStartCheckedFrom31 : checkedBetween (fun i => witness / i) 31 33 :=
  checkedBetween_of_fin (fun i => witness / i) 31 2 (by decide +kernel)

private theorem largeStartCheckedFrom33 : checkedBetween (fun i => witness / i) 33 35 :=
  checkedBetween_of_fin (fun i => witness / i) 33 2 (by decide +kernel)

private theorem largeStartCheckedFrom35 : checkedBetween (fun i => witness / i) 35 37 :=
  checkedBetween_of_fin (fun i => witness / i) 35 2 (by decide +kernel)

private theorem largeStartCheckedFrom37 : checkedBetween (fun i => witness / i) 37 39 :=
  checkedBetween_of_fin (fun i => witness / i) 37 2 (by decide +kernel)

private theorem largeStartCheckedFrom39 : checkedBetween (fun i => witness / i) 39 41 :=
  checkedBetween_of_fin (fun i => witness / i) 39 2 (by decide +kernel)

private theorem largeStartCheckedFrom41 : checkedBetween (fun i => witness / i) 41 43 :=
  checkedBetween_of_fin (fun i => witness / i) 41 2 (by decide +kernel)

private theorem largeStartCheckedFrom43 : checkedBetween (fun i => witness / i) 43 45 :=
  checkedBetween_of_fin (fun i => witness / i) 43 2 (by decide +kernel)

private theorem largeStartCheckedFrom45 : checkedBetween (fun i => witness / i) 45 47 :=
  checkedBetween_of_fin (fun i => witness / i) 45 2 (by decide +kernel)

private theorem largeStartCheckedFrom47 : checkedBetween (fun i => witness / i) 47 49 :=
  checkedBetween_of_fin (fun i => witness / i) 47 2 (by decide +kernel)

private theorem largeStartCheckedFrom49 : checkedBetween (fun i => witness / i) 49 51 :=
  checkedBetween_of_fin (fun i => witness / i) 49 2 (by decide +kernel)

private theorem largeStartCheckedFrom51 : checkedBetween (fun i => witness / i) 51 53 :=
  checkedBetween_of_fin (fun i => witness / i) 51 2 (by decide +kernel)

private theorem largeStartCheckedFrom53 : checkedBetween (fun i => witness / i) 53 55 :=
  checkedBetween_of_fin (fun i => witness / i) 53 2 (by decide +kernel)

private theorem largeStartCheckedFrom55 : checkedBetween (fun i => witness / i) 55 57 :=
  checkedBetween_of_fin (fun i => witness / i) 55 2 (by decide +kernel)

private theorem largeStartCheckedFrom57 : checkedBetween (fun i => witness / i) 57 59 :=
  checkedBetween_of_fin (fun i => witness / i) 57 2 (by decide +kernel)

private theorem largeStartCheckedFrom59 : checkedBetween (fun i => witness / i) 59 61 :=
  checkedBetween_of_fin (fun i => witness / i) 59 2 (by decide +kernel)

private theorem largeStartCheckedFrom61 : checkedBetween (fun i => witness / i) 61 63 :=
  checkedBetween_of_fin (fun i => witness / i) 61 2 (by decide +kernel)

private theorem largeStartCheckedFrom63 : checkedBetween (fun i => witness / i) 63 65 :=
  checkedBetween_of_fin (fun i => witness / i) 63 2 (by decide +kernel)

theorem largeStartChecked : checkedBetween (fun i => witness / i) 1 65 :=
  (checkedBetween_join (checkedBetween_join (checkedBetween_join (checkedBetween_join (checkedBetween_join largeStartCheckedFrom1 largeStartCheckedFrom3) (checkedBetween_join largeStartCheckedFrom5 largeStartCheckedFrom7)) (checkedBetween_join (checkedBetween_join largeStartCheckedFrom9 largeStartCheckedFrom11) (checkedBetween_join largeStartCheckedFrom13 largeStartCheckedFrom15))) (checkedBetween_join (checkedBetween_join (checkedBetween_join largeStartCheckedFrom17 largeStartCheckedFrom19) (checkedBetween_join largeStartCheckedFrom21 largeStartCheckedFrom23)) (checkedBetween_join (checkedBetween_join largeStartCheckedFrom25 largeStartCheckedFrom27) (checkedBetween_join largeStartCheckedFrom29 largeStartCheckedFrom31)))) (checkedBetween_join (checkedBetween_join (checkedBetween_join (checkedBetween_join largeStartCheckedFrom33 largeStartCheckedFrom35) (checkedBetween_join largeStartCheckedFrom37 largeStartCheckedFrom39)) (checkedBetween_join (checkedBetween_join largeStartCheckedFrom41 largeStartCheckedFrom43) (checkedBetween_join largeStartCheckedFrom45 largeStartCheckedFrom47))) (checkedBetween_join (checkedBetween_join (checkedBetween_join largeStartCheckedFrom49 largeStartCheckedFrom51) (checkedBetween_join largeStartCheckedFrom53 largeStartCheckedFrom55)) (checkedBetween_join (checkedBetween_join largeStartCheckedFrom57 largeStartCheckedFrom59) (checkedBetween_join largeStartCheckedFrom61 largeStartCheckedFrom63)))))
