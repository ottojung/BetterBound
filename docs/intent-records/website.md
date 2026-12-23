$id-3284028574868700
title: Front end on GitHub Pages
date: 2026/12/23
source: @ottojung
kind: decision

The public website is a static front end served by GitHub Pages.

$id-4893724839603540
title: Back end on Skrynia
date: 2026/12/23
source: @ottojung
kind: decision

The platform's stored data, such as verification results, lives in
Skrynia.

$id-4173997714345056
title: CI verifies submissions with Lean
date: 2026/12/23
source: @ottojung
kind: requirement

Continuous integration runs Lean to verify submissions. Verification
happens there, not in the website.

$id-8019639031387999
title: The website only displays results
date: 2026/12/23
source: @ottojung
kind: requirement

The website displays the results of verification. It does not verify
anything itself.
