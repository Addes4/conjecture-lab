# Run from this directory, after the three analysis scripts and figure-data.mjs.
# Base R independently aggregates the exported rows and plots the observed data.
genes <- read.csv("genes.csv")
risk <- read.csv("risk.csv")
labels <- read.csv("pathology.csv")
boundary <- read.csv("boundary.csv")
paths <- read.csv("continuity.csv")
example <- read.csv("D2-IGKC.csv")
immune <- read.csv("immune-spots.csv")
rotations <- read.csv("rotations.csv")
adjacent <- read.csv("adjacent-rotations.csv")
crops <- read.csv("crops.csv")
outlines <- read.csv("footprints.csv")
oblique <- read.csv("oblique.csv")
votes <- read.csv("votes.csv")
cortex <- read.csv("cortex.csv")
redacted <- read.csv("cortex-redacted.csv")
cortexRows <- subset(cortex, cut_direction != "intact")
cortexSummary <- aggregate(cbind(agreement, heldout_r) ~ donor + method, cortexRows, mean)
stopifnot(nrow(cortex) == 120, nrow(redacted) == 120)
stopifnot(abs(mean(subset(cortexRows, method == "expressionVotes")$agreement) - .8080374) < 1e-6)
print(cortexSummary)
voteCases <- aggregate(cbind(heldout_r, heldout_mae, landmark_rmse_um) ~ case + model, oblique, mean)
local <- subset(voteCases, model == "expressionVotes")
compass <- subset(voteCases, model == "compass")
stopifnot(identical(local$case, compass$case), nrow(oblique) == 448, nrow(votes) == 780)
stopifnot(sum(subset(oblique, model == "expressionVotes")$angle_error_degrees <= 10) == 107)
stopifnot(all(local$heldout_r > compass$heldout_r))
set.seed(8066)
gain <- local$heldout_r - compass$heldout_r
interval <- quantile(replicate(10000, mean(sample(gain, 8, replace = TRUE))), c(.025, .975))
print(aggregate(cbind(heldout_r, heldout_mae, landmark_rmse_um) ~ model, voteCases, mean))
print(interval)
geneCases <- aggregate(pearson_r ~ case + model, genes, mean)
geneSummary <- aggregate(pearson_r ~ model, geneCases, mean)
riskCases <- aggregate(cbind(mae_25, mae_50, mae_75, all_mae) ~ case + diagnostic, risk, mean)
riskSummary <- aggregate(cbind(mae_25, mae_50, mae_75, all_mae) ~ diagnostic, riskCases, mean)
policies <- aggregate(cbind(mae, boundary_retained, interior_retained) ~ policy, boundary, mean)
pathology <- subset(labels, eligible == TRUE | eligible == "true")
labelSummary <- aggregate(cbind(auroc, average_precision) ~ endpoint + arm, pathology, mean)

stopifnot(nrow(genes) == 2160, nrow(risk) == 1440, nrow(paths) == 32)
stopifnot(sum(unique(genes[c("hidden", "spots")])$spots) == 6778)
stopifnot(nrow(rotations) == 2640, nrow(adjacent) == 3696, nrow(crops) == 960)
stopifnot(all(subset(rotations, model == "guided")$angle_error_degrees <= 10))
stopifnot(all(subset(adjacent, model == "guided")$angle_error_degrees <= 10))
stopifnot(sum(subset(crops, model == "guided" & fraction == 0.35)$error_degrees <= 10) == 40)
stopifnot(abs(cor(example$measured, example$geometry) -
    subset(genes, hidden == "D2" & model == "geometry" & gene == "IGKC")$pearson_r) < 1e-6)
stopifnot(abs(subset(riskSummary, diagnostic == "spread")$mae_50 - 0.474404) < 1e-6)
print(geneSummary)
print(riskSummary)
print(policies)
print(labelSummary)

ink <- "#17162B"
muted <- "#55566F"
violet <- "#6846CC"
teal <- "#007C71"
orange <- "#C14B31"
lineColor <- "#DAD9E5"
paper <- "#FAF9FC"
lavender <- "#ECE7FE"
pdf("Tissue-Atlas.pdf", width = 8.5, height = 11, family = "Helvetica",
    title = "Tissue Atlas | What survives a missing section?", useDingbats = FALSE)
par(mar = rep(0, 4), xaxs = "i", yaxs = "i", bg = paper)

txt <- function(x, y, message, size = 10, color = ink, font = 1, align = 0) {
  text(x, y, message, adj = c(align, 0.5), col = color, font = font, cex = size / 12)
}

rule <- function(y) {
  segments(42, y, 570, y, col = lineColor)
}

page <- function(index, heading, title, subtitle) {
  plot.new()
  plot.window(xlim = c(0, 612), ylim = c(792, 0))
  rect(42, 33, 53, 44, col = violet, border = NA)
  txt(62, 39, "TISSUE ATLAS    /    RESEARCH NOTE", 10, ink, 2)
  txt(570, 39, paste0("0", index, "   /   07"), 10, muted, 2, 1)
  rule(57)
  txt(42, 83, heading, 10, violet, 2)
  txt(42, 117, title, 24, ink, 2)
  txt(42, 148, subtitle, 11, muted)
  rule(737)
  if (index == 7) {
    txt(42, 753, "Data: Maynard et al., doi:10.1038/s41593-020-00787-0, spatialLIBD and HumanPilot. Analysis by Tissue Atlas.", 8, muted)
  } else {
    txt(42, 753, "Data: Alma Andersson, HER2ST, doi:10.5281/zenodo.4751624, CC BY 4.0. New analysis by Tissue Atlas.", 8, muted)
  }
  txt(42, 766, "Exploratory research on multi-cell spots. Details, limitations, source papers and reproduction: REPORT.md.", 8, muted)
}

boxNote <- function(y, heading, first, second) {
  rect(42, y, 570, y + 84, col = lavender, border = NA)
  txt(58, y + 19, heading, 11, violet, 2)
  txt(58, y + 40, first, 10)
  txt(58, y + 57, second, 10)
}

spotMap <- function(data, values, left, top, title, caption, discrete = FALSE) {
  rect(left, top, left + 168, top + 148, col = ink, border = NA)
  factor <- min(148 / diff(range(data$x)), 130 / diff(range(data$y)))
  x <- left + 84 + (data$x - mean(range(data$x))) * factor
  y <- top + 74 + (data$y - mean(range(data$y))) * factor
  colors <- colorRampPalette(c("#414571", "#9556CC", "#F06389", "#FFDC7A"))(101)
  shade <- colors[1 + round(100 * values)]
  if (discrete) shade <- ifelse(values == 1, "#FFCE6D", "#525672")
  points(x, y, pch = 16, col = shade, cex = min(1.06, factor * 17))
  txt(left, top + 165, title, 10, ink, 2)
  txt(left, top + 181, caption, 9, muted)
}

page(1, "01   /   RECONSTRUCTION", "A near-perfect outline can hide a flip",
    "8 HER2-positive tumors   /   36 sections   /   13,618 spots   /   20 hidden planes   /   12 evaluation genes")
txt(42, 184, "Tumor D, plane 2: can the two neighboring planes predict IGKC?", 13, ink, 2)
maxLevel <- max(example[c("measured", "geometry", "expression")])
spotMap(example, example$geometry / maxLevel, 42, 204, "Geometry alone", "r = 0.190   /   -178.8 degrees")
spotMap(example, example$expression / maxLevel, 222, 204, "Geometry + expression", "r = 0.606   /   -1.3 degrees")
spotMap(example, example$measured / maxLevel, 402, 204, "Hidden measurement", "303 spots   /   same color scale")
txt(42, 411, "Bright dots indicate higher log expression. H&E landmarks locate the scoring grid, not the fit.", 10, muted)
txt(42, 448, "The gain almost disappears with an orientation control", 13, ink, 2)
modelKeys <- c("copy", "geometry", "upright", "molecular", "smooth", "graph")
modelLabels <- c("Left plane only", "Geometry alone", "Geometry within 45 degrees", "Geometry + expression", "Smooth deformation", "Pose graph")
for (i in seq_along(modelKeys)) {
  value <- geneSummary$pearson_r[geneSummary$model == modelKeys[i]]
  y <- 463 + 21 * i
  txt(42, y, modelLabels[i])
  segments(215, y, 510, y, col = lineColor)
  points(215 + (value - .25) * 8200, y, pch = 16, cex = 1.4, col = violet)
  txt(570, y, sprintf("%.4f", value), 10, ink, 2, 1)
}
txt(42, 614, "Mean within-plane Pearson r, averaged by gene, plane and tumor. Axis shown: 0.250 to 0.286.", 9, muted)
boxNote(637, "A second flip even improved the overlap score",
    "At D4, the flipped pose had Dice 0.939 but missed four H&E landmarks by 4.56 mm RMS.",
    "The post hoc 45-degree constraint scored 0.928 Dice with 0.19 mm RMS error.")

page(2, "02   /   ERROR FORECAST", "Agreement is a weak warning signal",
    "Which locations are safe to interpolate? Rank the spots first, then reveal the hidden measurements.")
txt(42, 187, "Mean absolute error among retained spots", 13, ink, 2)
txt(42, 207, "Lower is better. Each curve starts with the lowest-risk quarter and adds progressively harder spots.", 10, muted)
chartX <- c(100, 244, 388, 532)
chartY <- function(value) 450 - (value - .4) * 1050
for (tick in seq(.4, .6, .05)) {
  segments(90, chartY(tick), 540, chartY(tick), col = lineColor)
  txt(78, chartY(tick), sprintf("%.2f", tick), 9, muted, 1, 1)
}
keys <- c("pose", "flanks", "spread")
hues <- c(orange, violet, teal)
categories <- c("Rigid / smooth displacement", "Neighbor disagreement", "Local gene variation")
for (i in seq_along(keys)) {
  series <- subset(riskSummary, diagnostic == keys[i])
  values <- unlist(series[c("mae_25", "mae_50", "mae_75", "all_mae")])
  lines(chartX, chartY(values), col = hues[i], lwd = 2.2)
  points(chartX, chartY(values), col = hues[i], pch = 16)
  txt(c(42, 241, 434)[i], 505, categories[i], 10, hues[i], 2)
}
txt(chartX, 470, c("25%", "50%", "75%", "100%"), 10, muted, 1, .5)
txt(42, 548, "At 50% coverage, local variation reduced error in all eight tumors", 13, ink, 2)
txt(42, 572, "Choosing spots with little rigid/smooth displacement gave MAE 0.583, versus 0.576 for all spots.", 10)
txt(42, 590, "Local gene variation gave 0.474. Restricting selection to half of every predicted-expression decile", 10)
txt(42, 608, "still gave 0.529. This ranking is a relative warning signal, not a probability of correctness.", 10)
boxNote(637, "What actually changed?",
    "Every method evaluated the same expression predictions. Only the set of retained locations",
    "changed. A lower error can mean that the method discarded the most interesting tissue.")

page(3, "03   /   SELECTION BIAS", "The easiest spots miss the boundary",
    "A separate test used the study pathologist's annotations on one section from each tumor.")
txt(42, 184, "Share retained at transitions and in interiors", 13, ink, 2)
txt(42, 205, "Predict each gene from one neighbor. Keep half the spots with the lowest local variation.", 10, muted)
regions <- aggregate(cbind(boundary_retained, interior_retained) ~ case, subset(boundary, policy == "0"), mean)
axisX <- function(value) 140 + (value - 0.2) * 1000
for (tick in seq(.2, .6, .1)) {
  segments(axisX(tick), 241, axisX(tick), 442, col = lineColor)
  txt(axisX(tick), 230, sprintf("%.0f%%", tick * 100), 9, muted, 1, .5)
}
for (i in seq_len(nrow(regions))) {
  y <- 226 + 25 * i
  txt(42, y, paste("Tumor", regions$case[i]), 10)
  values <- c(regions$boundary_retained[i], regions$interior_retained[i])
  segments(axisX(values[1]), y, axisX(values[2]), y, col = muted, lwd = 1.5)
  points(axisX(values), c(y, y), col = c(orange, teal), pch = 16, cex = 1.4)
}
txt(42, 463, "Transition   /   45.9% retained", 10, orange, 2)
txt(306, 463, "Interior   /   53.7% retained", 10, teal, 2)
txt(42, 492, "A transition has a different determinate tissue label within 300 micrometers. This includes all", 10, muted)
txt(42, 508, "tissue interfaces, not just tumor margins. Unlabelled spots still participate in the filter.", 10, muted)
txt(42, 546, "A different selection policy recovered some of the lost coverage", 13, ink, 2)
txt(42, 570, "Using other tumors' labels, estimate tissue contrast on the neighbor. Within each contrast-variation", 10)
txt(42, 588, "decile, keep the quieter half for each gene. Transition retention rose to 48.2%, versus 52.3% for", 10)
txt(42, 606, "interiors. MAE rose from 0.504 to 0.518, still below the 0.608 unfiltered single-neighbor error.", 10)
boxNote(637, "Why report two numbers?",
    "Accuracy on selected spots alone hides uneven spatial coverage. Report error and retention by",
    "tissue context. This selection policy was exploratory; it did not improve every tumor.")

page(4, "04   /   SPATIAL EVIDENCE", "One marker does not make a boundary",
    "How much of the pathologist's map can a neighboring section recover without target expression?")
txt(42, 185, "Tumor H: 23 immune-infiltrate spots among 530 determinate labels", 13, ink, 2)
target <- subset(immune, case == "H")
scaleRank <- function(values) rank(values) / length(values)
spotMap(target, target$positive, 42, 204, "Pathologist labels", "Orange = immune infiltrate")
spotMap(target, scaleRank(target$adjacent_IGKC), 222, 204, "Neighbor IGKC rank", "AUROC 0.277")
spotMap(target, scaleRank(target$adjacent_contrast), 402, 204, "Neighbor panel rank", "AUROC 0.983")
txt(42, 410, "This is an illustrative extreme case. Right: a multi-gene contrast estimated only from tumors E, F and G.", 9, muted)
txt(42, 445, "Across the four tumors with enough immune labels", 13, ink, 2)
txt(42, 468, "Neighbor panel: mean AUROC 0.907 and average precision 0.658. Neighbor IGKC: 0.683 and", 10)
txt(42, 485, "0.259. The 180-degree control gave 0.443 and 0.106. Scores rank multi-cell regions, not cells.", 10)
txt(42, 525, "Would the same path appear if we shuffled the slides?", 13, ink, 2)
txt(42, 549, "At 200 micrometers, compare the strongest IGKC chain near KRT19 transitions to every distinct", 10)
txt(42, 566, "ordering. Counts below include the recorded order and treat its reverse as equivalent.", 10)
for (i in 1:4) {
  entry <- subset(paths, case == LETTERS[i] & radius_um == 200)
  label <- sprintf("%s    %d / %d", LETTERS[i], entry$orders_at_least_as_strong, entry$orders_total)
  txt(42 + 132 * (i - 1), 600, label, 13, violet, 2)
}
boxNote(637, "A chain is not a surface",
    "In all four six-section tumors, many reorderings gave an equally strong or stronger path.",
    "Even a path that survives two alignments cannot establish an unbroken immune-cell shell.")

page(5, "05   /   ROTATION STRESS TEST", "A molecular compass for upside-down slides",
    "Estimate a direction from 32 spatial gene profiles. Search five nearby angles with optimal transport.")
txt(42, 185, "Example: rotate D6, then register it to D4 without D5", 13, ink, 2)
txt(42, 207, "Error in degrees relative to the rigid alignment of four visual H&E marks. Lower is better.", 10, muted)
rotRows <- subset(rotations, hidden == "D5")
for (tick in seq(0, 180, 45)) {
  y <- 390 - tick * 0.82
  segments(90, y, 549, y, col = lineColor)
  txt(80, y, tick, 9, muted, 1, 1)
}
for (key in c("expression", "guided")) {
  rows <- rotRows[rotRows$model == key, ]
  x <- 94 + rows$applied_degrees * 1.36
  y <- 390 - rows$angle_error_degrees * 0.82
  hue <- if (key == "guided") teal else orange
  lines(x, y, col = hue, lwd = 1.7)
  points(x, y, pch = 16, col = hue)
}
txt(x, 411, seq(0, 330, 30), 9, muted, 1, .5)
txt(42, 438, "Ordinary expression OT", 10, orange, 2)
txt(225, 438, "Compass + OT", 10, teal, 2)
txt(570, 438, "Applied rotation (degrees)", 9, muted, 1, 1)
txt(42, 477, "The advantage was avoiding large failures, not improving every angle", 13, ink, 2)
txt(42, 501, "Twelve rotations per pair are repeated tests, not independent specimens. With 20 gap pairs plus", 10)
txt(42, 517, "28 adjacent pairs, expression OT had 13 errors over 90 degrees, the compass search had none.", 10)
txt(42, 533, "Original orientation: the compass did not improve hidden expression (r = 0.2810 vs. 0.2817).", 10)
txt(42, 567, "Trials within 10 degrees after one edge was removed", 11, ink, 2)
for (i in 1:3) {
  loss <- c(0.1, 0.2, 0.35)[i]
  series <- subset(crops, fraction == loss & model == "guided")
  label <- sprintf("%d%% lost:    %d / %d", round(loss * 100), sum(series$error_degrees <= 10), nrow(series))
  txt(42 + (i - 1) * 176, 600, label, 12, violet, 2)
}
boxNote(637, "What still fails?",
    "Cropping shifts the molecular directions. With 35% removed, two fits flipped by over 90 degrees.",
    "Can a method avoid relying on the center of a partly missing section? See the next experiment.")

page(6, "06   /   MISSING TISSUE", "Let local neighborhoods vote",
    "A second stress test: 28 adjacent pairs, four diagonal cuts, 35% of spots removed, random rotations.")
txt(42, 186, "Prediction of genes excluded from matching", 13, ink, 2)
txt(42, 207, "Each dot is one tumor's mean r. No H&E landmarks are used to compute the molecular score.", 10, muted)
position <- function(value) 130 + value * 1370
for (tick in seq(0, .3, .05)) {
  segments(position(tick), 243, position(tick), 442, col = lineColor)
  txt(position(tick), 230, sprintf("%.2f", tick), 9, muted, 1, .5)
}
for (i in 1:8) {
  y <- 226 + 25 * i
  txt(42, y, paste("Tumor", local$case[i]), 10)
  pair <- c(compass$heldout_r[i], local$heldout_r[i])
  segments(position(pair[1]), y, position(pair[2]), y, col = muted, lwd = 1.5)
  points(position(pair), c(y, y), col = c(violet, teal), pch = 16, cex = 1.5)
}
txt(42, 463, "Molecular compass    0.123", 10, violet, 2)
txt(302, 463, "Local expression votes    0.215", 10, teal, 2)
txt(42, 496, "At each angle, pairs of regions suggest translations. Similar expression profiles cast stronger", 10)
txt(42, 513, "votes. This lets the overlap move away from the center when one edge of the slide is missing.", 10)
txt(42, 548, "107 of 112 trials within 10 degrees of the visual reference", 13, ink, 2)
txt(42, 571, "The compass passed 46 trials. Shape-only votes passed 28. Shuffling molecular profiles between", 10)
txt(42, 588, "regions reduced the count to 19. All five errors over 10 degrees for local expression votes were", 10)
txt(42, 605, "in tumors A and B. Angle recovery does not guarantee accurate gene prediction.", 10)
boxNote(637, "What to test next",
    "These 112 perturbations reuse the same eight tumors. The method was designed after observing",
    "earlier crop failures. Freeze the method and test new specimens with real missing tissue.")

page(7, "07   /   CROSS-TISSUE CHECK", "The gap widens when tissue is missing",
    "External 10x Visium cortex data: 12 sections, six adjacent pairs, three donors and 47,681 spots.")
txt(42, 185, "Agreement with published cortical layers", 13, ink, 2)
txt(42, 205, "Registration code frozen; genes changed for cortex. Each cropped trial removed 35% of one plane.", 10, muted)
labelsX <- c("Geometry votes", "Shuffled profiles", "Molecular compass", "Molecular votes")
modelsX <- c("footprintVotes", "shuffledVotes", "compass", "expressionVotes")
for (i in 1:4) {
  group <- subset(cortex, method == modelsX[i])
  y <- 210 + 53 * i
  txt(42, y, labelsX[i], 10, ink, 2)
  for (intact in c(TRUE, FALSE)) {
    value <- mean(group$agreement[(group$cut_direction == "intact") == intact])
    color <- if (intact) violet else teal
    pos <- if (intact) y - 8 else y + 8
    rect(166, pos - 5, 166 + value * 365, pos + 5, col = color, border = NA)
    txt(174 + value * 365, pos, sprintf("%.1f%%", value * 100), 9, color, 2)
  }
}
txt(42, 458, "Intact    /    6 pairs", 10, violet, 2)
txt(260, 458, "Cropped and rotated    /    24 trials", 10, teal, 2)
txt(42, 492, "Agreement is the fraction of labelled spots whose nearest reference spot within 200 micrometers", 10)
txt(42, 510, "has the same label. Missing matches count as incorrect. These scores are not chance-adjusted.", 10)
txt(42, 545, "A second endpoint: 12 genes excluded from registration", 13, ink, 2)
txt(42, 569, "With intact inputs, mean r was 0.277 for local votes versus 0.275 for the compass. After cropping", 10)
txt(42, 587, "the comparison was 0.240 versus 0.195, favoring votes in all three donors. This is evidence on", 10)
txt(42, 605, "a different assay and tissue, not independent validation of tumor architecture.", 10)
boxNote(637, "Check for information shared with the reference",
    "Layer annotation used molecular information. Removing both named markers, MBP and PCP4,",
    "still gave 81.2% versus 60.3% cropped agreement for local votes versus compass.")
dev.off()
